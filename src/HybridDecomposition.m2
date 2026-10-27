needsPackage "NumericalAlgebraicGeometry";
needsPackage "LLLBases";
needsPackage "Msolve";
load "ExampleSystems.m2";
load "ToyExamples.m2";

-----------------------------------------------------------------------------
-- Approximate integer kernels
-----------------------------------------------------------------------------

primitiveVector = c -> (
    nonzero := select(c, x -> x != 0);
    if #nonzero == 0 then return null;
    g := fold(nonzero / (x -> abs x), gcd);
    result := apply(c, x -> x // g);
    firstNonzero := first select(result, x -> x != 0);
    if firstNonzero < 0 then -result else result
    );

relativeRelationResidual = (M,c) -> max apply(numrows M, i -> (
    value := sum(numcols M, j -> M_(i,j) * c#j);
    scale := 1 + sum(numcols M, j -> abs(M_(i,j)) * abs(c#j));
    abs(value) / scale
    ));

relationsAtScale = (M,scale,tolerance,maxHeight) -> (
    m := numcols M;
    realRows := apply(numrows M, i ->
        apply(m, j -> round(scale * realPart M_(i,j))));
    imaginaryRows := apply(numrows M, i ->
        apply(m, j -> round(scale * imaginaryPart M_(i,j))));
    lattice := matrix(ZZ, entries id_(ZZ^m) | realRows | imaginaryRows);
    reduced := LLL lattice;
    candidates := {};
    for j from 0 to numcols reduced - 1 do (
        c := primitiveVector apply(m, i -> reduced_(i,j));
        if c =!= null
        and max(c / abs) <= maxHeight
        and relativeRelationResidual(M,c) <= tolerance
        then candidates = append(candidates,c);
        );
    unique candidates
    );

integerRelations = method(Options => {
    RelationScale => 10^60,
    RelationTolerance => 10^(-12),
    RelationMaxHeight => 10^30
    });

integerRelations Matrix := o -> M -> (
    if numrows M == 0 or numcols M == 0 then
        error "integerRelations expects a nonempty matrix";
    scale := o.RelationScale;
    if class scale =!= ZZ or scale <= 0 then
        error "RelationScale must be a positive integer";
    firstRelations := relationsAtScale(
        M,scale,o.RelationTolerance,o.RelationMaxHeight);
    secondScale := max(1000, floor(scale/100));
    secondRelations := relationsAtScale(
        M,secondScale,o.RelationTolerance,o.RelationMaxHeight);
    stable := select(firstRelations, c -> member(c,secondRelations));
    new HashTable from {
        "Relations" => stable,
        "Residuals" => apply(stable, c -> relativeRelationResidual(M,c)),
        "FirstScaleRelations" => firstRelations,
        "SecondScaleRelations" => secondRelations,
        "Scale" => scale,
        "SecondScale" => secondScale
        }
    );

relationOptions = (M,o) -> integerRelations(M,
    RelationScale => o.RelationScale,
    RelationTolerance => o.RelationTolerance,
    RelationMaxHeight => o.RelationMaxHeight);

-- Numerical witness data
-----------------------------------------------------------------------------

pointMultiplicity = p -> if p.cache.?Multiplicity then p.cache.Multiplicity else 1;

refineAndPreserveMultiplicities = (W,multiplicities,o) -> (
    oldPoints := points W;
    if #oldPoints != #multiplicities then error "multiplicity list has the wrong length";
    newPoints := if o.RefineWitnessPoints then apply(#oldPoints, i -> refine(oldPoints#i,
        Software => o.DecompositionSoftware,
        Bits => o.RefinementBits,
        ErrorTolerance => o.RefinementTolerance,
        ResidualTolerance => o.RefinementTolerance,
        Iterations => o.RefinementIterations))
    else oldPoints;
    scan(#newPoints, i -> newPoints#i.cache.Multiplicity = multiplicities#i);
    witnessSet(W#Equations,W#Slice,newPoints)
    );

prepareWitnessSet = (W,o) -> (
    multiplicities := toList(points W / pointMultiplicity);
    singularFlags := toList(points W / (p -> status p === Singular));
    refinedW := refineAndPreserveMultiplicities(W,multiplicities,o);
    (refinedW,multiplicities,singularFlags)
    );

linearFormCoefficients = (n,seed,bound,attempt) -> (
    c := apply(n, i ->
        ((seed + attempt + 19*(i+1) + 7*(i+1)^2) % (2*bound+1)) - bound);
    if all(c, x -> x == 0) then {1} | drop(c,1) else c
    );

sliceSolutionsWithMultiplicity = (W,singularFlags,o) -> (
    system := equations W | slice W;
    rawSolutions := solveSystem(system,
        Software => o.DecompositionSoftware,
        Precision => o.RefinementBits);
    clusteredSolutions := solutionsWithMultiplicity(rawSolutions,
        Tolerance => o.ClusterTolerance);
    multiplicities := toList apply(#(points W), i -> (
        p := (points W)#i;
        -- Total-degree homotopies may return duplicate paths even at a
        -- regular solution.  Such duplicates are not local multiplicity.
        if not singularFlags#i then return 1;
        matches := select(clusteredSolutions, q ->
            areEqual(p,q,Tolerance => o.ClusterTolerance));
        if #matches != 1 then
            error "could not match a witness point to the clustered slice solutions";
        pointMultiplicity first matches
        ));
    (multiplicities,rawSolutions,clusteredSolutions)
    );

chooseSeparatingLinearForm = (witnessPoints,multiplicities,o) -> (
    n := #coordinates first witnessPoints;
    answer := null;
    attempt := 0;
    while answer === null and attempt < o.LinearFormAttempts do (
        c := linearFormCoefficients(n,o.LinearFormSeed,
            o.LinearFormCoefficientBound,attempt);
        values := toList apply(witnessPoints, p ->
            sum(n, i -> c#i * (coordinates p)#i));
        expanded := flatten apply(#values, j ->
            apply(multiplicities#j, k -> point {{values#j}}));
        clusters := solutionsWithMultiplicity(expanded,
            Tolerance => o.ClusterTolerance);
        if #clusters == #witnessPoints then answer = (c,values,clusters);
        attempt = attempt + 1;
        );
    if answer === null then
        error "could not find an integer linear form separating the witness points";
    answer
    );

clusterMultiplicityAt = (beta,clusters,tolerance) -> (
    matches := select(clusters, p ->
        abs((coordinates p)#0-beta) <= tolerance*(1+abs beta));
    if #matches != 1 then error "could not match a projected root to its cluster";
    pointMultiplicity first matches
    );

-----------------------------------------------------------------------------
-- f and the coordinate numerators
-----------------------------------------------------------------------------

fallingFactorial = (r,k) -> if k == 0 then 1 else product(k, j -> r-j);

multiplicityMatrix = (values,multiplicities) -> (
    N := sum multiplicities;
    C := ring first values;
    rows := flatten apply(#values, j -> apply(multiplicities#j, k ->
        apply(N+1, r -> if r < k then 0_C
            else promote(fallingFactorial(r,k),C) * values#j^(r-k))));
    matrix rows
    );

selectFullDegreeRelation = (relations,N) -> (
    candidates := select(relations, c -> #c == N+1 and c#N != 0);
    if #candidates == 0 then null else fold(drop(candidates,1), first candidates,
        (c,best) -> if max(c / abs) < max(best / abs) then c else best)
    );

primitivePolynomial = f -> (
    T := (gens ring f)#0;
    d := first degree f;
    coeffs := apply(d+1, i -> coefficient(T^i,f));
    g := fold(select(coeffs, x -> x != 0) / (x -> abs x), gcd);
    q := sum(d+1, i -> (coeffs#i // g) * T^i);
    if leadCoefficient q < 0 then -q else q
    );

polynomialFromRelation = c -> (
    P := ZZ(monoid[Variables => 1, VariableBaseName => "T"]);
    T := (gens P)#0;
    primitivePolynomial sum(#c, i -> c#i*T^i)
    );

polynomialCoefficients = f -> (
    T := (gens ring f)#0;
    apply(first degree f + 1, i -> coefficient(T^i,f))
    );

evaluateDerivativeAt = (f,beta) -> (
    coeffs := polynomialCoefficients f;
    if #coeffs <= 1 then 0*beta
    else sum(toList(1..(#coeffs-1)), i -> i*coeffs#i*beta^(i-1))
    );

coordinateRelationMatrix = (values,witnessPoints,coordinateIndex,fSquareFree) -> (
    s := first degree fSquareFree;
    rows := apply(#values, j -> (
        beta := values#j;
        derivativeValue := evaluateDerivativeAt(fSquareFree,beta);
        apply(s, r -> beta^r) |
            {-((coordinates witnessPoints#j)#coordinateIndex) * derivativeValue}
        ));
    matrix rows
    );

coordinateRepresentation = (M,P,o) -> (
    s := numcols M - 1;
    data := relationOptions(M,o);
    candidates := select(data#"Relations", c -> #c == s+1 and c#s != 0);
    if #candidates == 0 then return new HashTable from {
        "Reconstructed" => false, "Denominator" => null,
        "Numerator" => null, "RelationData" => data
        };
    c := fold(drop(candidates,1), first candidates,
        (candidate,best) -> if max(candidate / abs) < max(best / abs)
            then candidate else best);
    if c#s < 0 then c = -c;
    denominator := c#s;
    T := (gens P)#0;
    numerator := sum(s, r -> c#r*T^r);
    new HashTable from {
        "Reconstructed" => true,
        "Denominator" => denominator,
        "Numerator" => numerator,
        "Relation" => c,
        "Residual" => relativeRelationResidual(M,c),
        "RelationData" => data
        }
    );

componentRepresentation = method(Options => {
    RelationScale => 10^60, RelationTolerance => 10^(-12),
    RelationMaxHeight => 10^30, RefineWitnessPoints => true,
    RefinementBits => 300, RefinementTolerance => 10^(-70),
    RefinementIterations => 60, LinearFormSeed => 29,
    LinearFormCoefficientBound => 13, LinearFormAttempts => 100,
    ClusterTolerance => 10^(-6), ComputeSliceMultiplicities => true,
    DecompositionSoftware => M2engine,
    PrintResults => true
    });

componentRepresentation (WitnessSet,PolynomialRing) := o -> (W,inputRing) -> (
    (refinedW,cachedMultiplicities,singularFlags) := prepareWitnessSet(W,o);
    witnessPoints := toList points refinedW;
    (sliceMultiplicities,rawSliceSolutions,clusteredSliceSolutions) :=
        if o.ComputeSliceMultiplicities then
            sliceSolutionsWithMultiplicity(refinedW,singularFlags,o)
        else (toList apply(#witnessPoints, i -> 1),{},{});
    (linearCoefficients,values,clusters) := chooseSeparatingLinearForm(
        witnessPoints,sliceMultiplicities,o);
    multiplicities := toList apply(values, beta ->
        clusterMultiplicityAt(beta,clusters,o.ClusterTolerance));
    N := sum multiplicities;
    Mf := multiplicityMatrix(values,multiplicities);
    fRelationData := relationOptions(Mf,o);
    fRelation := selectFullDegreeRelation(fRelationData#"Relations",N);
    exactLinearForm := sum(numgens inputRing, i ->
        linearCoefficients#i * (gens inputRing)#i);

    baseRecord := new HashTable from {
        "Dimension" => dim refinedW, "Degree" => degree refinedW,
        "Hyperplanes" => slice refinedW,
        "WitnessSet" => refinedW, "WitnessPoints" => witnessPoints,
        "Multiplicities" => multiplicities, "LinearForm" => exactLinearForm,
        "CachedMultiplicities" => cachedMultiplicities,
        "SingularWitnessPoints" => singularFlags,
        "RawSliceSolutions" => rawSliceSolutions,
        "ClusteredSliceSolutions" => clusteredSliceSolutions,
        "LinearFormCoefficients" => linearCoefficients,
        "ProjectedValues" => values, "FRelationData" => fRelationData
        };
    if fRelation === null then return merge(baseRecord,new HashTable from {
        "f" => null, "SquareFreePart" => null,
        "CoordinateRepresentations" => {}, "Reconstructed" => false,
        "Failure" => "no stable full-degree integer relation for f"
        },(a,b)->b);

    if fRelation#N < 0 then fRelation = -fRelation;
    f := polynomialFromRelation fRelation;
    T := (gens ring f)#0;
    fSquareFree := primitivePolynomial(f // gcd(f,diff(T,f)));
    if first degree fSquareFree != #witnessPoints then return merge(baseRecord,
        new HashTable from {
            "f" => f, "SquareFreePart" => fSquareFree,
            "CoordinateRepresentations" => {}, "Reconstructed" => false,
            "Failure" => "squarefree degree differs from the number of distinct witness points"
            },(a,b)->b);

    coordinateData := apply(numgens inputRing, i -> coordinateRepresentation(
        coordinateRelationMatrix(values,witnessPoints,i,fSquareFree),ring f,o));
    success := all(coordinateData, h -> h#"Reconstructed");
    if o.PrintResults then (
        print("dimension " | toString(dim refinedW) | ", degree " | toString(degree refinedW));
        print("linear form = " | toString exactLinearForm);
        print("f = " | toString f);
        if success then scan(#coordinateData, i -> print(
            "g_" | toString(i+1) | " = (" |
            toString(coordinateData#i#"Numerator") | ")/" |
            toString(coordinateData#i#"Denominator")))
        else print "one or more coordinate relations could not be reconstructed";
        );
    merge(baseRecord,new HashTable from {
        "f" => f, "SquareFreePart" => fSquareFree,
        "CoordinateRepresentations" => coordinateData,
        "Denominators" => coordinateData / (h -> h#"Denominator"),
        "NumeratorPolynomials" => coordinateData / (h -> h#"Numerator"),
        "Reconstructed" => success,
        "Failure" => if success then null else "a coordinate relation failed",
        "FRelation" => fRelation,
        "FResidual" => relativeRelationResidual(Mf,fRelation)
        },(a,b)->b)
    );

-- Direct witness-set tests on the explicitly solved toy examples
-----------------------------------------------------------------------------

toyPolynomialResidual = (f,p) -> (
    R := ring f;
    z := coordinates p;
    abs sub(f,apply(numgens R, i -> (gens R)#i => z#i))
    );

evaluateUnivariateAt = (f,beta) -> (
    coefficients := polynomialCoefficients f;
    sum(#coefficients, i -> coefficients#i*beta^i)
    );

solveRUR = result -> (
    if not result#"Reconstructed" then
        error "cannot solve an RUR that was not reconstructed";
    f := result#"f";
    fRed := result#"SquareFreePart";
    coordinateData := result#"CoordinateRepresentations";
    projectedRoots := roots(f,Precision => 300);
    apply(projectedRoots, beta -> (
        derivativeValue := evaluateDerivativeAt(fRed,beta);
        if abs derivativeValue < 10^(-70) then
            error "encountered a multiple root of the squarefree part";
        point {apply(coordinateData, coordinateRecord ->
            evaluateUnivariateAt(coordinateRecord#"Numerator",beta) /
                (coordinateRecord#"Denominator"*derivativeValue))}
        ))
    );

verifyRUR = (system,result) -> (
    polynomials := if class system === Ideal then system_* else system;
    if #polynomials == 0 then error "verifyRUR expects a nonempty polynomial system";
    if not result#?"Reconstructed" or not result#"Reconstructed" then
        error "verifyRUR expects a reconstructed RUR";
    R := ring first polynomials;
    if any(polynomials, p -> ring p =!= R) then
        error "all input polynomials must belong to the same ring";
    if numgens R != #(result#"CoordinateRepresentations") then
        error "the RUR and polynomial system have different numbers of variables";

    P := QQ(monoid[Variables => 1, VariableBaseName => "T"]);
    T := (gens P)#0;
    moveUnivariatePolynomial := g ->
        (map(P,ring g,{T})) g;
    f := moveUnivariatePolynomial(result#"f");
    fPrime := diff(T,f);
    coordinateFunctions := apply(result#"CoordinateRepresentations", h ->
        moveUnivariatePolynomial(h#"Numerator") /
            (promote(h#"Denominator",P) * fPrime));
    K := frac P;
    substitution := map(K,R,apply(coordinateFunctions, g -> sub(g,K)));
    substitutedPolynomials := apply(polynomials, p -> substitution p);
    clearedNumerators := apply(substitutedPolynomials, numerator);
    remainders := apply(clearedNumerators, q -> q % f);
    verified := all(remainders, q -> q == 0);
    new HashTable from {
        "Verified" => verified,
        "f" => f,
        "fPrime" => fPrime,
        "CoordinateFunctions" => coordinateFunctions,
        "SubstitutedPolynomials" => substitutedPolynomials,
        "ClearedNumerators" => clearedNumerators,
        "Remainders" => remainders
        }
    );

samePointSets = (leftPoints,rightPoints,tolerance) -> (
    #leftPoints == #rightPoints
    and all(leftPoints, p -> #select(rightPoints, q ->
        areEqual(p,q,Tolerance => tolerance)) == 1)
    and all(rightPoints, q -> #select(leftPoints, p ->
        areEqual(p,q,Tolerance => tolerance)) == 1)
    );

printToySolutions = (exactDescriptions,numericalPoints) -> (
    oldPrintingPrecision := printingPrecision;
    printingPrecision = 20;
    print("exact solutions = " | toString exactDescriptions);
    print("numerical RUR solutions = " |
        toString apply(numericalPoints, coordinates));
    printingPrecision = oldPrintingPrecision;
    );

testToyExample = name -> (
    example := toyExamples#name;
    n := example#"n";
    d := example#"d";
    R := example#"Ring";
    I := example#"Ideal";
    H := example#"Hyperplanes";
    knownSolutions := example#"KnownSolutions";

    print("testing toy example " | name |
        " with (n,d) = (" | toString n | "," | toString d | ")");
    assert(coefficientRing R === QQ);
    assert(numgens R == n);
    assert(dim I == d);
    assert(numgens H == d);
    assert(all(H_*, h -> first degree h == 1));
    assert(dim(I+H) == 0);
    assert(degree(I+H) == #knownSolutions);
    assert(all(knownSolutions, p ->
        all(I_* | H_*, f -> toyPolynomialResidual(f,p) < 10^(-70))));

    result := componentRepresentation(
        example#"WitnessSet",
        R,
        RefineWitnessPoints => false,
        PrintResults => true);
    assert(result#"Reconstructed");
    assert(result#"Dimension" == d);
    assert(result#"Degree" == #knownSolutions);
    assert(#(result#"WitnessPoints") == #knownSolutions);
    rurSolutions := solveRUR result;
    printToySolutions(example#"KnownSolutionDescriptions",rurSolutions);
    assert(samePointSets(rurSolutions,knownSolutions,10^(-20)));
    print("toy example " | name | " completed");
    result
    );

testToyExamples = () -> (
    setRandomSeed 0;
    apply(toyExampleNames, testToyExample)
    );

-- Keep the old focused entry point for callers that only want the nodal cubic.
testNodalCubicToyWitnessSet = () -> (
    setRandomSeed 0;
    testToyExample "nodal-cubic-rational-slice"
    );

-----------------------------------------------------------------------------
-- Equidimensional-component test from ExampleSystems.m2
-----------------------------------------------------------------------------

randomRationalHyperplanes = (R,d,seed,coefficientBound) -> (
    setRandomSeed seed;
    variables := gens R;
    ideal apply(d, j ->
        sum(numgens R, i ->
            random(-coefficientBound,coefficientBound)*variables#i)
        + random(-coefficientBound,coefficientBound))
    );

squareComponentIdeal = J -> (
    K := ideal take(J_*,codim J);
    if not isSubset(J,K) or not isSubset(K,J) then
        error "the selected square component equations do not define the component";
    K
    );

solveAndRefineSquareSlice = (K,H) -> (
    F := K_* | H_*;
    rawSolutions := solveSystem(F,Software => M2engine,Precision => 300);
    system := polySystem F;
    apply(rawSolutions, p -> refine(system,p,
        Software => M2engine,
        Bits => 300,
        ErrorTolerance => 10^(-70),
        ResidualTolerance => 10^(-70),
        Iterations => 60))
    );

complexWitnessSetForDecomposition = (I,H,slicePoints) -> (
    R := ring I;
    C := CC_100(monoid[
        Variables => numgens R,
        VariableBaseName => "decompositionVariable"]);
    phi := map(C,R,gens C);
    complexI := ideal apply(I_*, f -> phi f);
    complexH := ideal apply(H_*, f -> phi f);
    witnessSet(complexI,complexH,slicePoints)
    );

randomSquareSubsystem = (I,d,seed,coefficientBound) -> (
    R := ring I;
    numberOfEquations := numgens R - d;
    inputPolynomials := I_*;
    if #inputPolynomials < numberOfEquations then
        error "the system has fewer equations than its supplied codimension";
    setRandomSeed seed;
    ideal apply(numberOfEquations, j -> (
        f := sum(#inputPolynomials, i ->
            random(-coefficientBound,coefficientBound)*inputPolynomials#i);
        if f == 0 then inputPolynomials#(j % #inputPolynomials)
        else f / leadCoefficient f
        ))
    );

rationalSliceParameterization = H -> (
    R := ring H;
    d := numgens H;
    n := numgens R;
    if d == 0 then return new HashTable from {
        "ParameterRing" => R, "Map" => map(R,R), "Images" => toList gens R,
        "PivotVariables" => {}, "FreeVariables" => toList(0..n-1)
        };
    A := matrix apply(d, j -> apply(n, i ->
        lift(coefficient((gens R)#i,H_j),QQ)));
    b := matrix apply(d, j -> {lift(coefficient(1_R,H_j),QQ)});
    pivotChoices := select(subsets(n,d), pivots ->
        det matrix apply(d, j -> apply(d, k -> A_(j,pivots#k))) != 0);
    if #pivotChoices == 0 then error "the slicing hyperplanes are dependent";
    pivots := first pivotChoices;
    freeVariables := select(toList(0..n-1), i -> not member(i,pivots));
    pivotMatrix := matrix apply(d, j -> apply(d, k -> A_(j,pivots#k)));
    S := QQ(monoid[
        Variables => n-d,
        VariableBaseName => "sliceVariable"]);
    parameters := gens S;
    rightHandSide := matrix apply(d, j -> {
        promote(b_(j,0),S) + sum(n-d, k ->
            promote(A_(j,freeVariables#k),S)*parameters#k)
        });
    pivotExpressions := -sub(inverse pivotMatrix,S)*rightHandSide;
    images := apply(n, i -> if member(i,pivots) then
        pivotExpressions_(position(pivots,j -> j == i),0)
        else parameters#(position(freeVariables,j -> j == i)));
    phi := map(S,R,images);
    if any(H_*, h -> phi h != 0) then
        error "failed to parameterize the rational slice";
    new HashTable from {
        "ParameterRing" => S, "Map" => phi, "Images" => images,
        "PivotVariables" => pivots, "FreeVariables" => freeVariables
        }
    );

liftSlicePoint = (parameterization,p) -> (
    S := parameterization#"ParameterRing";
    parameters := gens S;
    parameterCoordinates := coordinates p;
    substitutions := apply(numgens S, i ->
        parameters#i => parameterCoordinates#i);
    point {apply(parameterization#"Images", q -> sub(q,substitutions))}
    );

saveTopDimensionalWitnessData = (d,H,squareSubsystem,witnessPoints,
    normalizedResiduals,path) -> (
    output := openOut path;
    output << "-- Numerical top-dimensional slice checkpoint; load the source system first." << endl;
    output << "SavedTopDimensionalDimension = " << toExternalString d << ";" << endl;
    output << "SavedTopDimensionalHyperplanes = ideal " <<
        toExternalString(H_*) << ";" << endl;
    output << "SavedTopDimensionalSquareSubsystem = ideal " <<
        toExternalString(squareSubsystem_*) << ";" << endl;
    output << "SavedTopDimensionalWitnessPointCoordinates = " <<
        toExternalString apply(witnessPoints, coordinates) << ";" << endl;
    output << "SavedTopDimensionalNormalizedResiduals = " <<
        toExternalString normalizedResiduals << ";" << endl;
    close output;
    path
    );

printComponentRootsWithMultiplicities = (componentIndex,result) -> (
    rootsWithMultiplicities := apply(#(result#"ProjectedValues"), j ->
        ((result#"ProjectedValues")#j,(result#"Multiplicities")#j));
    oldPrintingPrecision := printingPrecision;
    printingPrecision = 20;
    print("component " | toString componentIndex |
        " projected roots and multiplicities:");
    scan(rootsWithMultiplicities, rootData ->
        print("  root = " | toString(rootData#0) |
            ", multiplicity = " | toString(rootData#1)));
    printingPrecision = oldPrintingPrecision;
    rootsWithMultiplicities
    );

topDimensionalRUR = method(Options => {
    RelationScale => 10^60, RelationTolerance => 10^(-12),
    RelationMaxHeight => 10^30, RefineWitnessPoints => true,
    SolvePrecision => 100,
    RefinementBits => 300, RefinementTolerance => 10^(-70),
    RefinementIterations => 60, LinearFormSeed => 29,
    LinearFormCoefficientBound => 13, LinearFormAttempts => 100,
    ClusterTolerance => 10^(-6), CandidateTolerance => 10^(-20),
    AcceptanceTolerance => 10^(-45),
    DecompositionSoftware => M2engine,
    SliceSeed => 0, SliceCoefficientBound => 5,
    EquationSeed => 1, EquationCoefficientBound => 5,
    DecompositionSeed => 0, Hyperplanes => null, SlicePoints => null,
    ComponentPointGroups => null,
    NumericalDataPath => null,
    PrintResults => true
    });

topDimensionalRUR (Ideal,ZZ) := o -> (I,d) -> (
    totalStartTime := cpuTime();
    setupStartTime := cpuTime();
    R := ring I;
    if coefficientRing R =!= QQ then
        error "topDimensionalRUR expects a system over QQ";
    if d < 0 or d > numgens R then
        error "the supplied dimension is outside the ambient range";
    H := if o.Hyperplanes === null then
        randomRationalHyperplanes(R,d,o.SliceSeed,o.SliceCoefficientBound)
        else o.Hyperplanes;
    if class H =!= Ideal or ring H =!= R then
        error "Hyperplanes must be an ideal in the input ring";
    if numgens H != d or any(H_*, h -> first degree h != 1) then
        error "Hyperplanes must contain exactly d linear polynomials";

    squareSubsystem := randomSquareSubsystem(I,d,
        o.EquationSeed,o.EquationCoefficientBound);
    sliceSystem := polySystem(squareSubsystem_* | H_*);
    sliceParameterization := rationalSliceParameterization H;
    reducedSquareSystem := apply(squareSubsystem_*, f ->
        (sliceParameterization#"Map") f);
    normalizedInputPolynomials := apply(I_*, f -> f / leadCoefficient f);
    setupSeconds := cpuTime() - setupStartTime;

    solutionStartTime := cpuTime();
    numericalSolveSeconds := 0;
    candidateFilteringSeconds := 0;
    initialSlicePoints := if o.SlicePoints === null then (
        numericalSolveStartTime := cpuTime();
        rawParameterSolutions := solveSystem(reducedSquareSystem,
            Software => o.DecompositionSoftware,
            Precision => o.SolvePrecision);
        numericalSolveSeconds = cpuTime() - numericalSolveStartTime;
        candidateFilteringStartTime := cpuTime();
        clusteredParameterSolutions := toList solutionsWithMultiplicity(
            rawParameterSolutions,Tolerance => o.ClusterTolerance);
        liftedSolutions := apply(clusteredParameterSolutions, p ->
            liftSlicePoint(sliceParameterization,p));
        approximateCandidates := select(liftedSolutions, p ->
            all(normalizedInputPolynomials | H_*, f ->
                toyPolynomialResidual(f,p) < o.CandidateTolerance));
        if o.PrintResults then print("square-subsystem candidates = " |
            toString(#liftedSolutions) | ", candidates on the full system = " |
            toString(#approximateCandidates));
        refinedCandidates := apply(approximateCandidates, p -> refine(sliceSystem,p,
            Software => o.DecompositionSoftware,
            Bits => o.RefinementBits,
            ErrorTolerance => o.RefinementTolerance,
            ResidualTolerance => o.RefinementTolerance,
            Iterations => o.RefinementIterations));
        acceptedCandidates := select(refinedCandidates, p ->
            all(normalizedInputPolynomials | H_*, f ->
                toyPolynomialResidual(f,p) < o.AcceptanceTolerance));
        candidateFilteringSeconds = cpuTime() - candidateFilteringStartTime;
        acceptedCandidates
        ) else toList o.SlicePoints;
    solutionSeconds := cpuTime() - solutionStartTime;
    if #initialSlicePoints == 0 then
        error "the supplied top-dimensional slice has no witness points";

    witnessRefinementStartTime := cpuTime();
    refinedSlicePoints := if o.RefineWitnessPoints then
        apply(initialSlicePoints, p -> refine(sliceSystem,p,
            Software => o.DecompositionSoftware,
            Bits => o.RefinementBits,
            ErrorTolerance => o.RefinementTolerance,
            ResidualTolerance => o.RefinementTolerance,
            Iterations => o.RefinementIterations))
        else initialSlicePoints;
    normalizedResiduals := apply(refinedSlicePoints, p ->
        apply(normalizedInputPolynomials | H_*, f ->
            toyPolynomialResidual(f,p)));
    if o.NumericalDataPath =!= null then
        saveTopDimensionalWitnessData(d,H,squareSubsystem,
            refinedSlicePoints,normalizedResiduals,o.NumericalDataPath);
    witnessRefinementSeconds := cpuTime() - witnessRefinementStartTime;

    decompositionStartTime := cpuTime();
    normalizedIdeal := ideal normalizedInputPolynomials;
    complexWitnessSet := complexWitnessSetForDecomposition(
        normalizedIdeal,H,refinedSlicePoints);
    numericalComponents := if o.ComponentPointGroups === null then (
        setRandomSeed o.DecompositionSeed;
        decompose complexWitnessSet
        ) else (
        groups := o.ComponentPointGroups;
        expectedIndices := toList(0..(#refinedSlicePoints-1));
        if sort flatten groups != expectedIndices then
            error "ComponentPointGroups must partition the witness-point indices";
        apply(groups, group -> (
            W := witnessSet(complexWitnessSet#Equations,
                complexWitnessSet#Slice,(points complexWitnessSet)_group);
            declareIrreducible W;
            W
            ))
        );
    decompositionSeconds := cpuTime() - decompositionStartTime;

    componentRURs := apply(#numericalComponents, componentIndex -> (
        componentStartTime := cpuTime();
        numericalComponent := numericalComponents#componentIndex;
        componentPoints := toList points numericalComponent;
        componentRefinementStartTime := cpuTime();
        refinedComponentPoints := if o.RefineWitnessPoints then
            apply(componentPoints, p -> refine(sliceSystem,p,
                Software => o.DecompositionSoftware,
                Bits => o.RefinementBits,
                ErrorTolerance => o.RefinementTolerance,
                ResidualTolerance => o.RefinementTolerance,
                Iterations => o.RefinementIterations))
            else componentPoints;
        componentRefinementSeconds := cpuTime() - componentRefinementStartTime;

        witnessSetConstructionStartTime := cpuTime();
        rationalWitnessSet := witnessSet(I,H,refinedComponentPoints);
        declareIrreducible rationalWitnessSet;
        witnessSetConstructionSeconds := cpuTime() -
            witnessSetConstructionStartTime;

        reconstructionStartTime := cpuTime();
        result := componentRepresentation(rationalWitnessSet,R,
            RelationScale => o.RelationScale,
            RelationTolerance => o.RelationTolerance,
            RelationMaxHeight => o.RelationMaxHeight,
            RefineWitnessPoints => false,
            RefinementBits => o.RefinementBits,
            RefinementTolerance => o.RefinementTolerance,
            RefinementIterations => o.RefinementIterations,
            LinearFormSeed => o.LinearFormSeed + componentIndex,
            LinearFormCoefficientBound => o.LinearFormCoefficientBound,
            LinearFormAttempts => o.LinearFormAttempts,
            ClusterTolerance => o.ClusterTolerance,
            ComputeSliceMultiplicities => false,
            DecompositionSoftware => o.DecompositionSoftware,
            PrintResults => o.PrintResults);
        reconstructionSeconds := cpuTime() - reconstructionStartTime;
        rootsWithMultiplicities := apply(#(result#"ProjectedValues"), j ->
            ((result#"ProjectedValues")#j,(result#"Multiplicities")#j));
        if o.PrintResults then rootsWithMultiplicities =
            printComponentRootsWithMultiplicities(componentIndex,result);
        result = merge(result,new HashTable from {
            "RootsWithMultiplicities" => rootsWithMultiplicities
            },(a,b) -> b);
        if not result#"Reconstructed" then (
            componentTotalSeconds := cpuTime() - componentStartTime;
            componentTimings := new HashTable from {
                "PointRefinement" => componentRefinementSeconds,
                "WitnessSetConstruction" => witnessSetConstructionSeconds,
                "RURReconstruction" => reconstructionSeconds,
                "SymbolicVerification" => 0,
                "Total" => componentTotalSeconds
                };
            if o.PrintResults then print("component " |
                toString componentIndex | " timings (CPU seconds): " |
                toString componentTimings);
            return merge(result,new HashTable from {
                "ComponentIndex" => componentIndex,
                "SystemVerification" => null,
                "SliceVerification" => null,
                "SymbolicallyVerified" => false,
                "Timings" => componentTimings
                },(a,b) -> b)
            );

        verificationStartTime := cpuTime();
        systemVerification := verifyRUR(I,result);
        sliceVerification := verifyRUR(I_* | H_*,result);
        verificationSeconds := cpuTime() - verificationStartTime;
        componentTotalSeconds = cpuTime() - componentStartTime;
        componentTimings = new HashTable from {
            "PointRefinement" => componentRefinementSeconds,
            "WitnessSetConstruction" => witnessSetConstructionSeconds,
            "RURReconstruction" => reconstructionSeconds,
            "SymbolicVerification" => verificationSeconds,
            "Total" => componentTotalSeconds
            };
        if o.PrintResults then print("component " |
            toString componentIndex | " timings (CPU seconds): " |
            toString componentTimings);
        merge(result,new HashTable from {
            "ComponentIndex" => componentIndex,
            "SystemVerification" => systemVerification,
            "SliceVerification" => sliceVerification,
            "SymbolicallyVerified" =>
                systemVerification#"Verified" and sliceVerification#"Verified",
            "Timings" => componentTimings
            },(a,b) -> b)
        ));

    reconstructionTotalSeconds := sum apply(componentRURs, result ->
        (result#"Timings")#"RURReconstruction");
    verificationTotalSeconds := sum apply(componentRURs, result ->
        (result#"Timings")#"SymbolicVerification");
    totalSeconds := cpuTime() - totalStartTime;
    timings := new HashTable from {
        "Setup" => setupSeconds,
        "NumericalSolution" => numericalSolveSeconds,
        "CandidateFilteringAndInitialRefinement" => candidateFilteringSeconds,
        "SolutionAndFiltering" => solutionSeconds,
        "WitnessRefinementAndCheckpoint" => witnessRefinementSeconds,
        "NumericalDecomposition" => decompositionSeconds,
        "RURReconstruction" => reconstructionTotalSeconds,
        "SymbolicVerification" => verificationTotalSeconds,
        "Components" => componentRURs / (result -> result#"Timings"),
        "Total" => totalSeconds
        };
    if o.PrintResults then print("top-dimensional RUR timings (CPU seconds): " |
        toString timings);
    new HashTable from {
        "InputIdeal" => I,
        "Dimension" => d,
        "Hyperplanes" => H,
        "SquareSubsystem" => squareSubsystem,
        "SliceParameterization" => sliceParameterization,
        "WitnessPoints" => refinedSlicePoints,
        "NormalizedResiduals" => normalizedResiduals,
        "NumericalComponents" => numericalComponents,
        "DecompositionMethod" => if o.ComponentPointGroups === null
            then "Monodromy" else "ProvidedPointGroups",
        "ComponentRURs" => componentRURs,
        "Timings" => timings,
        "Verified" => all(componentRURs, result ->
            result#?"SymbolicallyVerified" and result#"SymbolicallyVerified")
        }
    );

saveTopDimensionalRURData = (result,path) -> (
    output := openOut path;
    output << "-- Generated by saveTopDimensionalRURData; load the source system first." << endl;
    output << "SavedTopDimensionalDimension = " <<
        toExternalString(result#"Dimension") << ";" << endl;
    output << "SavedTopDimensionalHyperplanes = ideal " <<
        toExternalString((result#"Hyperplanes")_*) << ";" << endl;
    output << "SavedTopDimensionalSquareSubsystem = ideal " <<
        toExternalString((result#"SquareSubsystem")_*) << ";" << endl;
    output << "SavedTopDimensionalWitnessPointCoordinates = " <<
        toExternalString apply(result#"WitnessPoints", coordinates) << ";" << endl;
    output << "SavedTopDimensionalNormalizedResiduals = " <<
        toExternalString(result#"NormalizedResiduals") << ";" << endl;
    output << "SavedTopDimensionalTimings = " <<
        toExternalString(result#"Timings") << ";" << endl;
    output << "SavedTopDimensionalComponentPointCoordinates = " <<
        toExternalString apply(result#"NumericalComponents", W ->
            apply(toList points W, coordinates)) << ";" << endl;
    output << "SavedRURRing = QQ[T];" << endl;
    P := QQ[T];
    moveUnivariatePolynomial := g ->
        (map(P,ring g,{(gens P)#0})) g;
    savedRURs := apply(result#"ComponentRURs", component ->
        new HashTable from {
            "ComponentIndex" => component#"ComponentIndex",
            "Degree" => component#"Degree",
            "LinearFormCoefficients" => component#"LinearFormCoefficients",
            "f" => if component#"f" === null then null
                else moveUnivariatePolynomial(component#"f"),
            "SquareFreePart" => if component#"SquareFreePart" === null then null
                else moveUnivariatePolynomial(component#"SquareFreePart"),
            "NumeratorPolynomials" => apply(component#"NumeratorPolynomials",
                g -> if g === null then null else moveUnivariatePolynomial(g)),
            "Denominators" => component#"Denominators",
            "Reconstructed" => component#"Reconstructed",
            "SymbolicallyVerified" => component#"SymbolicallyVerified",
            "Timings" => component#"Timings"
            });
    output << "SavedTopDimensionalRURs = " <<
        toExternalString savedRURs << ";" << endl;
    output << "SavedTopDimensionalVerified = " <<
        toExternalString(result#"Verified") << ";" << endl;
    close output;
    path
    );

printNumericalPointSet = (label,pointSet) -> (
    oldPrintingPrecision := printingPrecision;
    printingPrecision = 20;
    print(label | " = " | toString apply(pointSet, coordinates));
    printingPrecision = oldPrintingPrecision;
    );

testSys2449EquidimensionalComponents = () -> (
    example := getExampleSystem "Sys2449";
    R := example#"Ring";
    I := ideal(example#"Polynomials");
    d := dim I;
    topComponents := select(minimalPrimes I, J -> dim J == d);

    assert(numgens R == 11);
    assert(d == 8);
    assert(#topComponents == 2);
    assert(sort apply(topComponents, degree) == {1,3});
    assert(sum(topComponents / degree) == degree I);

    H := randomRationalHyperplanes(R,d,2449,5);
    assert(coefficientRing ring H === QQ);
    assert(numgens H == d);
    assert(all(H_*, h -> first degree h == 1));
    assert(dim(I+H) == 0);
    assert(degree(I+H) == 4);

    print "testing Sys2449 top-dimensional equidimensional part";
    print("dimension = " | toString d |
        ", irreducible component degrees = " |
        toString sort apply(topComponents, degree));
    print("random rational hyperplanes = " | toString H_*);

    initialPointsByComponent := apply(topComponents, J -> (
        K := squareComponentIdeal J;
        slicePoints := solveAndRefineSquareSlice(K,H);
        assert(#slicePoints == degree J);
        assert(all(slicePoints, p -> all(J_* | H_*, f ->
            toyPolynomialResidual(f,p) < 10^(-70))));
        slicePoints
        ));
    initialSlicePoints := flatten initialPointsByComponent;
    assert(#initialSlicePoints == 4);
    assert(all(initialSlicePoints, p -> all(I_* | H_*, f ->
        toyPolynomialResidual(f,p) < 10^(-70))));

    topResult := topDimensionalRUR(I,d,
        Hyperplanes => H,
        SlicePoints => initialSlicePoints,
        DecompositionSeed => 3011,
        PrintResults => true);
    numericalComponents := topResult#"NumericalComponents";
    assert(#numericalComponents == 2);
    assert(sort apply(numericalComponents, degree) == {1,3});
    print("numerically grouped component degrees = " |
        toString sort apply(numericalComponents, degree));

    componentResults := topResult#"ComponentRURs";
    scan(componentResults, result -> (
        componentDegree := result#"Degree";
        matchingComponents := select(topComponents, J ->
            degree J == componentDegree);
        assert(#matchingComponents == 1);
        J := first matchingComponents;
        assert(result#"Reconstructed");
        assert(result#"Dimension" == d);
        assert(result#"Degree" == componentDegree);
        assert(result#"SymbolicallyVerified");

        rurSolutions := solveRUR result;
        refinedPoints := result#"WitnessPoints";
        printNumericalPointSet("numerical slice solutions",refinedPoints);
        printNumericalPointSet("numerical RUR solutions",rurSolutions);
        assert(samePointSets(rurSolutions,refinedPoints,10^(-20)));
        assert(all(rurSolutions, p -> all(I_* | H_*, f ->
            toyPolynomialResidual(f,p) < 10^(-20))));
        ));
    assert(topResult#"Verified");
    print "Sys2449 equidimensional-component test completed";
    merge(topResult,new HashTable from {"Example" => example},(a,b) -> b)
    );

testSteiner = () -> (
    testStartTime := cpuTime();
    needsPackage "Msolve";
    load "../assets/examples/steiner.m2";
    I := SteinerIdeal;
    R := SteinerRing;

    print "testing Steiner from scratch";
    dimensionStartTime := cpuTime();
    dimensionElapsedTiming := elapsedTiming msolveLeadMonomials(
        I,Threads => 4,Verbosity => 0);
    dimensionElapsedSeconds := dimensionElapsedTiming#0;
    leadMonomials := dimensionElapsedTiming#1;
    d := dim ideal leadMonomials;
    dimensionSeconds := cpuTime() - dimensionStartTime;
    assert(d == 2);
    assert(d == SteinerDimension);

    H := ideal(
        3*z3+3*z4+z5+5*z6,
        5*z2+3*z3-4*z4+z5-3*z6+5);
    exactSliceRURStartTime := cpuTime();
    exactSliceRURElapsedTiming := elapsedTiming msolveRUR(
        I+H,Threads => 4,Verbosity => 0);
    exactSliceRURElapsedSeconds := exactSliceRURElapsedTiming#0;
    exactSliceRUR := exactSliceRURElapsedTiming#1;
    exactSliceRURSeconds := cpuTime() - exactSliceRURStartTime;
    exactF := exactSliceRUR#"findRootsUniPoly";
    exactDegree := first degree exactF;
    assert(exactSliceRUR#"degree" == 20);
    assert(exactDegree == 4);
    assert(#factor exactF == 1);

    exactNumerators := take(
        -exactSliceRUR#"numerator",numgens R);
    exactCoordinateData := apply(exactNumerators, g ->
        new HashTable from {
            "Numerator" => g,
            "Denominator" => 1,
            "Reconstructed" => true
            });
    exactComponent := new HashTable from {
        "Reconstructed" => true,
        "f" => exactF,
        "SquareFreePart" => exactF,
        "CoordinateRepresentations" => exactCoordinateData
        };
    exactVerification := verifyRUR(I,exactComponent);
    exactSliceVerification := verifyRUR(I_* | H_*,exactComponent);
    assert(exactVerification#"Verified");
    assert(exactSliceVerification#"Verified");

    -- The irreducible exact projection polynomial puts all four reduced slice
    -- points in one component group.  No saved points or saved RUR are used.
    topElapsedTiming := elapsedTiming topDimensionalRUR(I,d,
        Hyperplanes => H,
        EquationSeed => 271828,
        ComponentPointGroups => {toList(0..exactDegree-1)},
        CandidateTolerance => 10^(-10),
        AcceptanceTolerance => 10^(-45),
        RelationScale => 10^40,
        PrintResults => true);
    topElapsedSeconds := topElapsedTiming#0;
    topResult := topElapsedTiming#1;
    assert(#(topResult#"WitnessPoints") == exactDegree);
    assert(#(topResult#"ComponentRURs") == 1);
    assert(topResult#"Verified");

    numericalComponent := first topResult#"ComponentRURs";
    assert(numericalComponent#"Degree" == exactDegree);
    assert(numericalComponent#"SymbolicallyVerified");
    exactPoints := solveRUR exactComponent;
    numericalPoints := solveRUR numericalComponent;
    assert(samePointSets(exactPoints,topResult#"WitnessPoints",10^(-20)));
    assert(samePointSets(numericalPoints,topResult#"WitnessPoints",10^(-20)));
    assert(samePointSets(exactPoints,numericalPoints,10^(-20)));
    assert(all(exactPoints, p -> all(I_* | H_*, f ->
        toyPolynomialResidual(f,p) < 10^(-20))));

    print("Steiner from-scratch test completed: dimension " |
        toString d | ", square-subsystem candidates filtered to " |
        toString exactDegree | " points, exact and reconstructed RURs verified");
    testTimings := new HashTable from {
        "DimensionComputation" => dimensionSeconds,
        "ExactSliceRUR" => exactSliceRURSeconds,
        "TopDimensionalRUR" => topResult#"Timings",
        "Total" => cpuTime() - testStartTime
        };
    elapsedTimings := new HashTable from {
        "MsolveDimension" => dimensionElapsedSeconds,
        "MsolveExactSliceRUR" => exactSliceRURElapsedSeconds,
        "MsolveTotal" => dimensionElapsedSeconds + exactSliceRURElapsedSeconds,
        "TopDimensionalRUR" => topElapsedSeconds,
        "TopDimensionalRURToMsolveRURRatio" =>
            topElapsedSeconds / exactSliceRURElapsedSeconds,
        "TopDimensionalRURToMsolveTotalRatio" => topElapsedSeconds /
            (dimensionElapsedSeconds + exactSliceRURElapsedSeconds)
        };
    print("Steiner test timings (CPU seconds): " | toString testTimings);
    print("Steiner elapsed-time comparison (seconds): " |
        toString elapsedTimings);
    merge(topResult,new HashTable from {
        "ExactSliceRUR" => exactSliceRUR,
        "ExactComponent" => exactComponent,
        "ExactVerification" => exactVerification,
        "ExactSliceVerification" => exactSliceVerification,
        "ExactRURPoints" => exactPoints,
        "NumericalRURPoints" => numericalPoints,
        "TestTimings" => testTimings,
        "ElapsedTimings" => elapsedTimings
        },(a,b) -> b)
    );

testSteinerRecordedRUR = () -> (
    load "../assets/examples/steiner.m2";
    load "../assets/examples/steiner-results.m2";

    assert(SteinerDimension == 2);
    assert(SavedTopDimensionalDimension == SteinerDimension);
    assert(numgens SavedTopDimensionalHyperplanes == SteinerDimension);
    assert(#SavedTopDimensionalWitnessPointCoordinates == 4);
    assert(#SavedTopDimensionalComponentPointCoordinates == 1);
    assert(#first SavedTopDimensionalComponentPointCoordinates == 4);
    assert(SavedTopDimensionalTimings#?"NumericalSolution");
    assert(SavedTopDimensionalTimings#?"RURReconstruction");
    assert(SavedSteinerTestTimings#?"DimensionComputation");
    assert(SavedSteinerElapsedTimings#?"MsolveExactSliceRUR");
    assert(SavedSteinerElapsedTimings#?"TopDimensionalRUR");
    assert(all(flatten SavedTopDimensionalNormalizedResiduals,
        residual -> residual < 10^(-45)));
    assert(SavedTopDimensionalVerified);

    savedComponent := first SavedTopDimensionalRURs;
    assert(savedComponent#"Degree" == 4);
    coordinateData := apply(#(savedComponent#"NumeratorPolynomials"), i ->
        new HashTable from {
            "Numerator" => (savedComponent#"NumeratorPolynomials")#i,
            "Denominator" => (savedComponent#"Denominators")#i,
            "Reconstructed" => true
            });
    component := new HashTable from {
        "Reconstructed" => true,
        "f" => savedComponent#"f",
        "SquareFreePart" => savedComponent#"SquareFreePart",
        "CoordinateRepresentations" => coordinateData
        };
    verification := verifyRUR(SteinerIdeal,component);
    sliceVerification := verifyRUR(
        SteinerIdeal_* | SavedTopDimensionalHyperplanes_*,component);
    assert(verification#"Verified");
    assert(sliceVerification#"Verified");
    assert(all(verification#"Remainders", remainder -> remainder == 0));
    assert(all(sliceVerification#"Remainders", remainder -> remainder == 0));
    print "recorded Steiner RUR verification completed";
    new HashTable from {
        "Dimension" => SteinerDimension,
        "Hyperplanes" => SavedTopDimensionalHyperplanes,
        "WitnessPointCoordinates" => SavedTopDimensionalWitnessPointCoordinates,
        "ComponentRUR" => savedComponent,
        "Timings" => SavedTopDimensionalTimings,
        "TestTimings" => SavedSteinerTestTimings,
        "ElapsedTimings" => SavedSteinerElapsedTimings,
        "Verification" => verification,
        "SliceVerification" => sliceVerification
        }
    );

testExamples = () -> new HashTable from {
    "ToyExamples" => testToyExamples(),
    "Sys2449" => testSys2449EquidimensionalComponents(),
    "Steiner" => testSteiner(),
    "SteinerRecorded" => testSteinerRecordedRUR()
    };

end;

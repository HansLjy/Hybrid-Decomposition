needsPackage "NumericalAlgebraicGeometry";
needsPackage "LLLBases";
needsPackage "Msolve";
load "ExampleSystems.m2";
load "ToyExamples.m2";

univariatePolynomialRing = coefficientField -> (
    univariateSymbol := getSymbol "T";
    coefficientField(monoid[{univariateSymbol},
        MonomialOrder => GRevLex])
    );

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

chooseSpecifiedSeparatingLinearForm = (witnessPoints,multiplicities,
    coefficients,o) -> (
    n := #coordinates first witnessPoints;
    if #coefficients != n then
        error "LinearFormCoefficients must have one entry per ambient variable";
    if all(coefficients, x -> x == 0) then
        error "LinearFormCoefficients must not be identically zero";
    values := toList apply(witnessPoints, p ->
        sum(n, i -> coefficients#i * (coordinates p)#i));
    expanded := flatten apply(#values, j ->
        apply(multiplicities#j, k -> point {{values#j}}));
    clusters := solutionsWithMultiplicity(expanded,
        Tolerance => o.ClusterTolerance);
    if #clusters != #witnessPoints then
        error "the supplied linear form does not separate the witness points";
    (coefficients,values,clusters)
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
    P := univariatePolynomialRing ZZ;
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
    LinearFormCoefficients => null,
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
    (linearCoefficients,values,clusters) :=
        if o.LinearFormCoefficients === null then
            chooseSeparatingLinearForm(witnessPoints,sliceMultiplicities,o)
        else chooseSpecifiedSeparatingLinearForm(witnessPoints,
            sliceMultiplicities,o.LinearFormCoefficients,o);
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

    P := univariatePolynomialRing QQ;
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

-----------------------------------------------------------------------------
-- Parametric geometric resolution of the top-dimensional part
-----------------------------------------------------------------------------

randomLinearForms = (R,count,seed,coefficientBound) -> (
    setRandomSeed seed;
    variables := gens R;
    forms := apply(count, j -> (
        coefficients := apply(numgens R, i ->
            random(-coefficientBound,coefficientBound));
        if all(coefficients, c -> c == 0) then
            coefficients = apply(numgens R, i -> if i == j then 1 else 0);
        sum(numgens R, i -> coefficients#i*variables#i)
        ));
    coefficientMatrix := matrix apply(forms, h -> apply(numgens R, i ->
        lift(coefficient((gens R)#i,h),QQ)));
    if rank coefficientMatrix != count then
        error "the generated linear forms are dependent";
    forms
    );

randomRationalParameterPoint = (dimension,numeratorBound,denominatorBound) -> (
    if numeratorBound <= 0 or denominatorBound <= 0 then
        error "rational sample bounds must be positive";
    apply(dimension, j ->
        random(-numeratorBound,numeratorBound) / random(1,denominatorBound))
    );

randomIntegerParameterPoint = (dimension,integerBound) -> (
    if integerBound <= 0 then error(
        "the integer sample bound must be positive");
    apply(dimension, j -> random(-integerBound,integerBound))
    );

parameterPolynomialRing = dimension -> (
    parameterSymbol := getSymbol "y";
    parameterVariables := apply(dimension, i -> parameterSymbol_(i+1));
    QQ(monoid[parameterVariables,MonomialOrder => GRevLex])
    );

univariateCoefficientList = (f,length) -> (
    T := (gens ring f)#0;
    apply(length, i -> coefficient(T^i,f))
    );

normalizeFiberRepresentation = (result,D) -> (
    if result === null or not result#?"Reconstructed"
    or not result#"Reconstructed" then return null;
    f0 := result#"SquareFreePart";
    if f0 === null or first degree f0 != D then return null;
    Q := univariatePolynomialRing QQ;
    T := (gens Q)#0;
    moveToRationals := map(Q,ring f0,{T});
    fRational := moveToRationals f0;
    leading := leadCoefficient fRational;
    fMonic := fRational / leading;
    coordinatePolynomials := apply(result#"CoordinateRepresentations", h ->
        moveToRationals(h#"Numerator") /
            (promote(h#"Denominator",QQ)*leading));
    new HashTable from {
        "f" => fMonic,
        "CoordinatePolynomials" => coordinatePolynomials,
        "fCoefficients" => univariateCoefficientList(fMonic,D),
        "CoordinateCoefficients" => apply(coordinatePolynomials, g ->
            univariateCoefficientList(g,D)),
        "RawRepresentation" => result
        }
    );

solveNumericalSlice = (I,H,squareSubsystem,o) -> (
    sliceSystem := polySystem(squareSubsystem_* | H_*);
    normalizedInput := apply(I_*, f -> f / leadCoefficient f);
    parameterization := rationalSliceParameterization H;
    reducedSystem := apply(squareSubsystem_*, f ->
        (parameterization#"Map") f);
    rawParameterSolutions := solveSystem(reducedSystem,
        Software => o.DecompositionSoftware,
        Precision => o.SolvePrecision);
    clustered := toList solutionsWithMultiplicity(rawParameterSolutions,
        Tolerance => o.ClusterTolerance);
    reducedPolySystem := polySystem reducedSystem;
    refinedParameterSolutions := apply(clustered, p ->
        refine(reducedPolySystem,p,
            Software => o.DecompositionSoftware,
            Bits => o.RefinementBits,
            ErrorTolerance => o.RefinementTolerance,
            ResidualTolerance => o.RefinementTolerance,
            Iterations => o.RefinementIterations));
    lifted := apply(refinedParameterSolutions, p ->
        liftSlicePoint(parameterization,p));
    candidateIndices := select(#lifted, i ->
        all(normalizedInput | H_*, f ->
            toyPolynomialResidual(f,lifted#i) < o.CandidateTolerance));
    candidates := apply(candidateIndices, i -> lifted#i);
    candidateMultiplicities := apply(candidateIndices, i ->
        pointMultiplicity(clustered#i));
    refined := apply(candidates, p -> refine(sliceSystem,p,
        Software => o.DecompositionSoftware,
        Bits => o.RefinementBits,
        ErrorTolerance => o.RefinementTolerance,
        ResidualTolerance => o.RefinementTolerance,
        Iterations => o.RefinementIterations));
    acceptedIndices := select(#refined, i ->
        all(normalizedInput | H_*, f ->
            toyPolynomialResidual(f,refined#i) < o.AcceptanceTolerance));
    accepted := apply(acceptedIndices, i -> refined#i);
    multiplicities := apply(acceptedIndices, i ->
        candidateMultiplicities#i);
    new HashTable from {
        "Hyperplanes" => H,
        "SliceSystem" => sliceSystem,
        "Parameterization" => parameterization,
        "RawParameterSolutions" => rawParameterSolutions,
        "ClusteredParameterSolutions" => clustered,
        "RefinedParameterSolutions" => refinedParameterSolutions,
        "ClusterMultiplicities" => multiplicities,
        "LiftedCandidates" => lifted,
        "CandidateIndices" => candidateIndices,
        "CandidatePoints" => candidates,
        "RefinedPoints" => refined,
        "AcceptedPoints" => accepted
        }
    );

numericalGeometricFiber = (I,d,H,squareSubsystem,primitiveCoefficients,D,o) -> (
    R := ring I;
    sliceData := solveNumericalSlice(I,H,squareSubsystem,o);
    accepted := sliceData#"AcceptedPoints";
    if D =!= null and #accepted != D then (
        if o.PrintResults then print("independent fiber has " |
            toString(#accepted) | " accepted points; expected " | toString D);
        return null;
        );
    fiberDegree := if D === null then #accepted else D;
    if fiberDegree == 0 then return null;
    W := witnessSet(I,H,accepted);
    result := componentRepresentation(W,R,
        RelationScale => o.RelationScale,
        RelationTolerance => o.RelationTolerance,
        RelationMaxHeight => o.RelationMaxHeight,
        RefineWitnessPoints => false,
        LinearFormCoefficients => primitiveCoefficients,
        ClusterTolerance => o.ClusterTolerance,
        ComputeSliceMultiplicities => false,
        DecompositionSoftware => o.DecompositionSoftware,
        PrintResults => false);
    normalizedRepresentation := normalizeFiberRepresentation(result,fiberDegree);
    if normalizedRepresentation === null then (
        if o.PrintResults then print("fiber RUR reconstruction failed: " |
            toString(result#"Failure"));
        return null;
        );
    symbolicVerification := verifyRUR(I_* | H_*,result);
    if not symbolicVerification#"Verified" then (
        if o.PrintResults then print(
            "fiber RUR failed exact substitution modulo f");
        return null;
        );
    primitiveValues := accepted / (p ->
        sum(#primitiveCoefficients, i ->
            primitiveCoefficients#i*(coordinates p)#i));
    rurRootResiduals := primitiveValues / (beta ->
        abs evaluateUnivariateAt(normalizedRepresentation#"f",beta));
    maximumRURRootResidual := max rurRootResiduals;
    if maximumRURRootResidual >= o.CandidateTolerance then (
        if o.PrintResults then print("fiber RUR root residual " |
            toString maximumRURRootResidual | " exceeds tolerance");
        return null;
        );
    merge(normalizedRepresentation,new HashTable from {
        "FiberHyperplanes" => H, "FiberPoints" => accepted,
        "PrimitiveValues" => primitiveValues,
        "RURRootResiduals" => rurRootResiduals,
        "MaximumRURRootResidual" => maximumRURRootResidual,
        "SymbolicVerification" => symbolicVerification,
        "SymbolicallyVerified" => true,
        "SliceData" => sliceData
        },(a,b) -> b)
    );

computeGeometricResolutionFiber = method(Options => {
    GeometricDegree => null,
    RelationScale => 10^60, RelationTolerance => 10^(-12),
    RelationMaxHeight => 10^30, SolvePrecision => 100,
    RefinementBits => 300, RefinementTolerance => 10^(-70),
    RefinementIterations => 60, ClusterTolerance => 10^(-6),
    CandidateTolerance => 10^(-10), AcceptanceTolerance => 10^(-45),
    DecompositionSoftware => M2engine,
    EquationSeed => 1, EquationCoefficientBound => 5,
    PrintResults => false
    });

computeGeometricResolutionFiber (Ideal,ZZ,List) := o ->
    (I,d,fiberSpecification) -> (
    if #fiberSpecification != 3 then error(
        "fiber specification must be {projectionForms, primitiveForm, parameterPoint}");
    projectionForms := fiberSpecification#0;
    primitiveForm := fiberSpecification#1;
    parameterPoint := fiberSpecification#2;
    R := ring I;
    n := numgens R;
    if coefficientRing R =!= QQ then
        error "computeGeometricResolutionFiber expects an ideal over QQ";
    if #projectionForms != d or #parameterPoint != d then
        error "projection forms and parameter point must have length d";
    if ring primitiveForm =!= R then
        error "the primitive element must belong to the input ring";
    primitiveCoefficients := apply(n, i ->
        lift(coefficient((gens R)#i,primitiveForm),QQ));
    H := ideal apply(d, j -> projectionForms#j-parameterPoint#j);
    squareSubsystem := randomSquareSubsystem(I,d,o.EquationSeed,
        o.EquationCoefficientBound);
    fiber := numericalGeometricFiber(I,d,H,squareSubsystem,
        primitiveCoefficients,o.GeometricDegree,o);
    if fiber === null then return null;
    merge(fiber,new HashTable from {
        "ParameterPoint" => parameterPoint,
        "SquareSubsystem" => squareSubsystem
        },(a,b) -> b)
    );

evaluateParameterPolynomial = (q,parameterPoint) -> (
    Y := ring q;
    substitutions := apply(numgens Y, i ->
        (gens Y)#i => parameterPoint#i);
    lift(sub(q,substitutions),QQ)
    );

rationalInterpolationCandidate = (samplePoints,values,Y,
    numeratorDegree,denominatorDegree,validationCount) -> (
    numeratorMonomials := flatten entries basis(0,numeratorDegree,Y);
    denominatorMonomials := flatten entries basis(0,denominatorDegree,Y);
    unknownCount := #numeratorMonomials + #denominatorMonomials;
    fitCount := unknownCount-1;
    if #samplePoints < fitCount+validationCount then return null;
    rows := apply(fitCount, sampleIndex -> (
        a := samplePoints#sampleIndex;
        v := values#sampleIndex;
        apply(numeratorMonomials, m -> evaluateParameterPolynomial(m,a)) |
        apply(denominatorMonomials, m ->
            -v*evaluateParameterPolynomial(m,a))
        ));
    kernelGenerators := gens kernel matrix(QQ,rows);
    if numcols kernelGenerators != 1 then return null;
    numeratorPolynomial := sum(#numeratorMonomials, i ->
        kernelGenerators_(i,0)*numeratorMonomials#i);
    denominatorPolynomial := sum(#denominatorMonomials, i ->
        kernelGenerators_(#numeratorMonomials+i,0)*denominatorMonomials#i);
    if denominatorPolynomial == 0 then return null;
    candidate := sub(numeratorPolynomial,frac Y) /
        sub(denominatorPolynomial,frac Y);
    validationIndices := if fitCount >= #samplePoints then {}
        else toList(fitCount..(#samplePoints-1));
    valid := all(validationIndices, sampleIndex -> (
        a := samplePoints#sampleIndex;
        denominatorValue := evaluateParameterPolynomial(
            denominator candidate,a);
        denominatorValue != 0 and
        evaluateParameterPolynomial(numerator candidate,a) ==
            values#sampleIndex*denominatorValue
        ));
    if valid then candidate else null
    );

rationalInterpolate = (samplePoints,values,Y,maxDegree,validationCount) -> (
    -- Noether-normalized geometric resolutions usually have polynomial
    -- coefficient functions.  Try that cheap and common case first.
    for numeratorDegree from 0 to maxDegree do (
        polynomialCandidate := rationalInterpolationCandidate(samplePoints,
            values,Y,numeratorDegree,0,validationCount);
        if polynomialCandidate =!= null then return polynomialCandidate;
        );
    best := null;
    bestSize := infinity;
    for numeratorDegree from 0 to maxDegree do
        for denominatorDegree from 0 to maxDegree do (
            if denominatorDegree == 0 then continue;
            numeratorSize := #flatten entries basis(0,numeratorDegree,Y);
            denominatorSize := #flatten entries basis(0,denominatorDegree,Y);
            candidateSize := numeratorSize+denominatorSize;
            if candidateSize < bestSize then (
                candidate := rationalInterpolationCandidate(samplePoints,
                    values,Y,numeratorDegree,denominatorDegree,
                    validationCount);
                if candidate =!= null then (
                    best = candidate;
                    bestSize = candidateSize;
                    );
                );
            );
    best
    );

densePolynomialInterpolate = (samplePoints,values,Y,degreeBound) -> (
    monomialCount := #flatten entries basis(0,degreeBound,Y);
    if #samplePoints < monomialCount then return null;
    candidate := rationalInterpolationCandidate(samplePoints,values,Y,
        degreeBound,0,0);
    if candidate === null then return null;
    candidateDenominator := denominator candidate;
    if first degree candidateDenominator != 0 then return null;
    polynomial := (numerator candidate) /
        leadCoefficient candidateDenominator;
    if polynomial === null or first degree polynomial > degreeBound then
        return null;
    polynomial
    );

rationalInterpolationVectorCandidate = (samplePoints,valueVectors,Y,
    numeratorDegree,denominatorDegree,validationCount) -> (
    numeratorMonomials := flatten entries basis(0,numeratorDegree,Y);
    denominatorMonomials := flatten entries basis(0,denominatorDegree,Y);
    outputCount := #(first valueVectors);
    numeratorSize := #numeratorMonomials;
    denominatorSize := #denominatorMonomials;
    unknownCount := outputCount*numeratorSize+denominatorSize;
    fitCount := ceiling((unknownCount-1)/outputCount);
    if #samplePoints < fitCount+validationCount then return null;
    rows := flatten apply(fitCount, sampleIndex -> (
        a := samplePoints#sampleIndex;
        apply(outputCount, outputIndex -> (
            numeratorBlocks := flatten apply(outputCount, blockIndex ->
                if blockIndex == outputIndex then
                    apply(numeratorMonomials, m ->
                        evaluateParameterPolynomial(m,a))
                else apply(numeratorSize, i -> 0_QQ));
            numeratorBlocks | apply(denominatorMonomials, m ->
                -(valueVectors#sampleIndex#outputIndex)*
                    evaluateParameterPolynomial(m,a))
            ))
        ));
    kernelGenerators := gens kernel matrix(QQ,rows);
    if numcols kernelGenerators != 1 then return null;
    denominatorPolynomial := sum(denominatorSize, i ->
        kernelGenerators_(outputCount*numeratorSize+i,0)*
            denominatorMonomials#i);
    if denominatorPolynomial == 0 then return null;
    candidates := apply(outputCount, outputIndex -> (
        numeratorPolynomial := sum(numeratorSize, i ->
            kernelGenerators_(outputIndex*numeratorSize+i,0)*
                numeratorMonomials#i);
        sub(numeratorPolynomial,frac Y) /
            sub(denominatorPolynomial,frac Y)
        ));
    validationIndices := if fitCount >= #samplePoints then {}
        else toList(fitCount..(#samplePoints-1));
    valid := all(validationIndices, sampleIndex -> (
        a := samplePoints#sampleIndex;
        denominatorValue := evaluateParameterPolynomial(
            denominator first candidates,a);
        denominatorValue != 0 and all(outputCount, outputIndex ->
            evaluateParameterPolynomial(numerator candidates#outputIndex,a)
            == valueVectors#sampleIndex#outputIndex*denominatorValue)
        ));
    if valid then candidates else null
    );

rationalInterpolateVector = (samplePoints,valueVectors,Y,maxDegree,
    validationCount) -> (
    outputCount := #(first valueVectors);
    best := null;
    bestSize := infinity;
    for numeratorDegree from 0 to maxDegree do
        for denominatorDegree from 0 to maxDegree do (
            numeratorSize := #flatten entries basis(0,numeratorDegree,Y);
            denominatorSize := #flatten entries basis(0,denominatorDegree,Y);
            candidateSize := outputCount*numeratorSize+denominatorSize;
            if candidateSize < bestSize then (
                candidate := rationalInterpolationVectorCandidate(
                    samplePoints,valueVectors,Y,numeratorDegree,
                    denominatorDegree,validationCount);
                if candidate =!= null then (
                    best = candidate;
                    bestSize = candidateSize;
                    );
                );
            );
    best
    );

assembleGeometricPolynomial = (d,D,projectionForms,primitiveForm,
    parameterRing,samples,interpolationDegree,validationCount) -> (
    Y := parameterRing;
    K := frac Y;
    P := univariatePolynomialRing K;
    T := (gens P)#0;
    samplePoints := samples / (s -> s#"ParameterPoint");
    fCoefficientFunctions := if class interpolationDegree === List then (
        if #interpolationDegree != D then error(
            "the interpolation degree profile must have one entry " |
            "for each nonleading coefficient of f");
        apply(D, r -> rationalInterpolate(samplePoints,
            samples / (s -> (s#"fCoefficients")#r),Y,
            interpolationDegree#r,validationCount))
        ) else rationalInterpolateVector(samplePoints,
            samples / (s -> s#"fCoefficients"),Y,interpolationDegree,
            validationCount);
    if class fCoefficientFunctions === List
    and any(fCoefficientFunctions, c -> c === null) then return null;
    if fCoefficientFunctions === null then return null;
    f := T^D + sum(D, r -> promote(fCoefficientFunctions#r,P)*T^r);
    new HashTable from {
        "Dimension" => d, "Degree" => D,
        "ProjectionForms" => projectionForms,
        "PrimitiveElement" => primitiveForm,
        "ParameterRing" => Y, "FunctionField" => K,
        "ResolutionRing" => P, "f" => f,
        "fCoefficientFunctions" => fCoefficientFunctions,
        "Samples" => samples,
        "ValidationSamples" => validationCount
        }
    );

assembleBoundedGeometricPolynomial = (d,D,m,projectionForms,primitiveForm,
    parameterRing,samples) -> (
    Y := parameterRing;
    K := frac Y;
    P := univariatePolynomialRing K;
    T := (gens P)#0;
    samplePoints := samples / (s -> s#"ParameterPoint");
    degreeBounds := apply(m, r -> D-r);
    fCoefficientFunctions := apply(m, r ->
        densePolynomialInterpolate(samplePoints,
            samples / (s -> (s#"fCoefficients")#r),Y,
            degreeBounds#r));
    if any(fCoefficientFunctions, c -> c === null) then return null;
    f := T^m + sum(m, r ->
        promote(fCoefficientFunctions#r,P)*T^r);
    new HashTable from {
        "Dimension" => d,
        "TopDimensionalDegree" => D,
        "FiberDegree" => m,
        "Degree" => m,
        "CoefficientDegreeBounds" => degreeBounds,
        "ProjectionForms" => projectionForms,
        "PrimitiveElement" => primitiveForm,
        "ParameterRing" => Y,
        "FunctionField" => K,
        "ResolutionRing" => P,
        "f" => f,
        "fCoefficientFunctions" => fCoefficientFunctions,
        "Samples" => samples
        }
    );

geometricPolynomialFiberResidual = (result,fiber) -> (
    coefficientFunctions := result#"fCoefficientFunctions";
    parameterPoint := fiber#"ParameterPoint";
    Y := result#"ParameterRing";
    coefficientValues := apply(coefficientFunctions, c ->
        if ring c === Y then
            evaluateParameterPolynomial(c,parameterPoint)
        else evaluateParameterPolynomial(numerator c,parameterPoint) /
            evaluateParameterPolynomial(denominator c,parameterPoint));
    D := result#"Degree";
    Q := univariatePolynomialRing QQ;
    T := (gens Q)#0;
    specializedF := T^D + sum(D, r -> coefficientValues#r*T^r);
    primitiveForm := result#"PrimitiveElement";
    R := ring primitiveForm;
    primitiveCoefficients := apply(numgens R, i ->
        lift(coefficient((gens R)#i,primitiveForm),QQ));
    primitiveValues := fiber#"FiberPoints" / (p ->
        sum(numgens R, i -> primitiveCoefficients#i*(coordinates p)#i));
    max apply(primitiveValues, beta ->
        abs evaluateUnivariateAt(specializedF,beta))
    );

assembleGeometricResolution = (I,d,D,projectionForms,
    primitiveForm,parameterRing,samples,interpolationDegree,
    validationCount) -> (
    Y := parameterRing;
    K := frac Y;
    P := univariatePolynomialRing K;
    T := (gens P)#0;
    samplePoints := samples / (s -> s#"ParameterPoint");
    fCoefficientFunctions := rationalInterpolateVector(samplePoints,
        samples / (s -> s#"fCoefficients"),Y,interpolationDegree,
        validationCount);
    coordinateCoefficientFunctions := apply(numgens ring I, i ->
        rationalInterpolateVector(samplePoints,
            samples / (s -> (s#"CoordinateCoefficients")#i),
            Y,interpolationDegree,validationCount));
    if fCoefficientFunctions === null
    or any(coordinateCoefficientFunctions, c -> c === null) then
        return null;
    f := T^D + sum(D, r -> promote(fCoefficientFunctions#r,P)*T^r);
    coordinatePolynomials := apply(coordinateCoefficientFunctions,
        coefficients -> sum(D, r -> promote(coefficients#r,P)*T^r));
    new HashTable from {
        "InputIdeal" => I, "Dimension" => d, "Degree" => D,
        "ProjectionForms" => projectionForms,
        "PrimitiveElement" => primitiveForm,
        "ParameterRing" => Y, "FunctionField" => K,
        "ResolutionRing" => P, "f" => f,
        "NumeratorPolynomials" => coordinatePolynomials,
        "fCoefficientFunctions" => fCoefficientFunctions,
        "CoordinateCoefficientFunctions" => coordinateCoefficientFunctions
        }
    );

inverseModuloUnivariate = (a,m) -> (
    P := ring a;
    oldR := m;
    r := a;
    oldS := 0_P;
    s := 1_P;
    while r != 0 do (
        (q,newR) := quotientRemainder(oldR,r);
        oldR = r;
        r = newR;
        newS := oldS-q*s;
        oldS = s;
        s = newS;
        );
    if first degree oldR != 0 then return null;
    C := coefficientRing P;
    oldS * promote(1_C / leadCoefficient oldR,P)
    );

verifyGeometricResolution = result -> (
    I := result#"InputIdeal";
    R := ring I;
    Y := result#"ParameterRing";
    K := result#"FunctionField";
    P := result#"ResolutionRing";
    T := (gens P)#0;
    f := result#"f";
    fPrime := diff(T,f);
    inverseDerivative := inverseModuloUnivariate(fPrime,f);
    squareFree := inverseDerivative =!= null;
    if not squareFree then return new HashTable from {
        "Verified" => false, "SquareFree" => false,
        "CoordinateFunctionsModuloF" => {},
        "EquationRemainders" => {}, "ProjectionRemainders" => {},
        "PrimitiveElementRemainder" => null
        };
    coordinateFunctions := result#"NumeratorPolynomials" /
        (g -> (g*inverseDerivative) % f);
    phi := map(P,R,coordinateFunctions);
    equationRemainders := apply(I_*, q -> (phi q) % f);
    projectionRemainders := apply(#(result#"ProjectionForms"), j -> (
        parameter := promote(promote((gens Y)#j,K),P);
        (phi((result#"ProjectionForms")#j)-parameter) % f
        ));
    primitiveRemainder := (phi(result#"PrimitiveElement")-T) % f;
    verified := squareFree
        and all(equationRemainders, q -> q == 0)
        and all(projectionRemainders, q -> q == 0)
        and primitiveRemainder == 0;
    new HashTable from {
        "Verified" => verified, "SquareFree" => squareFree,
        "CoordinateFunctionsModuloF" => coordinateFunctions,
        "EquationRemainders" => equationRemainders,
        "ProjectionRemainders" => projectionRemainders,
        "PrimitiveElementRemainder" => primitiveRemainder
        }
    );

saveGeometricPolynomialTrainingCheckpoint = (path,data) -> (
    output := openOut path;
    output << "Partial geometric-polynomial training checkpoint" << endl;
    output << "D = " << toString(data#"D") << endl;
    output << "m = " << toString(data#"m") << endl;
    output << "N = " << toString(data#"N") << endl;
    output << "coefficient degree bounds = " <<
        toString(data#"CoefficientDegreeBounds") << endl;
    output << "degree-slice forms = " <<
        toString(data#"DegreeSliceForms") << endl;
    output << "degree-slice parameter point = " <<
        toString(data#"DegreeSlicePoint") << endl;
    output << "degree-slice hyperplanes = " <<
        toString((data#"DegreeSliceHyperplanes")_*) << endl;
    output << "degree-slice numerical points = " <<
        toString((data#"DegreeSlicePoints") / coordinates) << endl;
    output << "square subsystem = " <<
        toString((data#"SquareSubsystem")_*) << endl;
    output << "projection forms = " <<
        toString(data#"ProjectionForms") << endl;
    output << "primitive form = " <<
        toString(data#"PrimitiveElement") << endl;
    scan(#(data#"TrainingSamples"), i -> (
        sample := (data#"TrainingSamples")#i;
        output << "training sample " << toString(i+1) << endl;
        output << "  parameter point = " <<
            toString(sample#"ParameterPoint") << endl;
        output << "  sample kind = " <<
            toString(sample#"SampleKind") << endl;
        output << "  hyperplanes = " <<
            toString((sample#"FiberHyperplanes")_*) << endl;
        output << "  numerical points = " <<
            toString((sample#"FiberPoints") / coordinates) << endl;
        output << "  RUR f = " << toString(sample#"f") << endl;
        output << "  RUR coefficients = " <<
            toString(sample#"fCoefficients") << endl;
        output << "  maximum RUR root residual = " <<
            toString(sample#"MaximumRURRootResidual") << endl;
        output << "  symbolically verified modulo f = " <<
            toString(sample#"SymbolicallyVerified") << endl;
        output << "  exact substitution remainders = " <<
            toString(sample#"SymbolicVerification"#"Remainders") << endl;
        ));
    output << "rejected samples = " <<
        toString(data#"RejectedSamples") << endl;
    close output;
    path
    );

topDimensionalGeometricPolynomial = method(Options => {
    DegreeSliceForms => null, DegreeSlicePoint => null,
    DegreeSliceSeed => 104729, DegreeSlicePointSeed => 130363,
    DegreeSliceAttempts => 3,
    ProjectionForms => null, PrimitiveElement => null,
    ProjectionSeed => 314159, PrimitiveElementSeed => 271828,
    LinearFormCoefficientBound => 13,
    TrainingSamplePoints => null, ValidationSamplePoints => null,
    TrainingCheckpointPath => null,
    ValidationSamples => 3, ValidationTolerance => 10^(-18),
    SampleSeed => 161803, SampleNumeratorBound => 97,
    SampleDenominatorBound => 89, IntegerSamplesFirst => true,
    IntegerSampleAttempts => 50, SampleIntegerBound => 97,
    MaximumFiberAttempts => 500,
    RelationScale => 10^60, RelationTolerance => 10^(-12),
    RelationMaxHeight => 10^30, SolvePrecision => 100,
    RefinementBits => 300, RefinementTolerance => 10^(-70),
    RefinementIterations => 60, ClusterTolerance => 10^(-6),
    CandidateTolerance => 10^(-10), AcceptanceTolerance => 10^(-45),
    DecompositionSoftware => M2engine,
    EquationSeed => 1, EquationCoefficientBound => 5,
    PrintResults => true
    });

topDimensionalGeometricPolynomial (Ideal,ZZ) := o -> (I,d) -> (
    totalStart := cpuTime();
    R := ring I;
    n := numgens R;
    if coefficientRing R =!= QQ then error(
        "topDimensionalGeometricPolynomial expects an ideal over QQ");
    if d < 0 or d > n then error(
        "the supplied dimension is outside the ambient range");
    if o.IntegerSampleAttempts < 0 then error(
        "IntegerSampleAttempts must be nonnegative");
    squareSubsystem := randomSquareSubsystem(I,d,o.EquationSeed,
        o.EquationCoefficientBound);

    if o.DegreeSliceAttempts <= 0 then error(
        "DegreeSliceAttempts must be positive");
    degreeSliceAttemptCount := if o.DegreeSliceForms =!= null
        and o.DegreeSlicePoint =!= null then 1 else o.DegreeSliceAttempts;
    degreeSliceAttempts := {};
    degreeSliceData := null;
    degreeSliceForms := null;
    degreeSlicePoint := null;
    degreeSliceHyperplanes := null;
    scan(degreeSliceAttemptCount, attempt -> (
        attemptForms := if o.DegreeSliceForms === null then
            randomLinearForms(R,d,o.DegreeSliceSeed+attempt,
                o.LinearFormCoefficientBound)
            else toList o.DegreeSliceForms;
        if #attemptForms != d then error(
            "DegreeSliceForms must contain d linear forms");
        attemptPoint := if o.DegreeSlicePoint === null then (
            setRandomSeed(o.DegreeSlicePointSeed+attempt);
            randomRationalParameterPoint(d,o.SampleNumeratorBound,
                o.SampleDenominatorBound)
            ) else toList o.DegreeSlicePoint;
        if #attemptPoint != d then error(
            "DegreeSlicePoint must have length d");
        attemptHyperplanes := ideal apply(d, j ->
            attemptForms#j-attemptPoint#j);
        attemptData := solveNumericalSlice(I,attemptHyperplanes,
            squareSubsystem,o);
        degreeSliceAttempts = append(degreeSliceAttempts,
            new HashTable from {
                "Forms" => attemptForms,
                "ParameterPoint" => attemptPoint,
                "Hyperplanes" => attemptHyperplanes,
                "SliceData" => attemptData,
                "AcceptedPointCount" => #(attemptData#"AcceptedPoints")
                });
        if degreeSliceData === null
        or #(attemptData#"AcceptedPoints") >
            #(degreeSliceData#"AcceptedPoints") then (
            degreeSliceData = attemptData;
            degreeSliceForms = attemptForms;
            degreeSlicePoint = attemptPoint;
            degreeSliceHyperplanes = attemptHyperplanes;
            );
        if o.PrintResults then print("degree-slice attempt " |
            toString(attempt+1) | "/" | toString degreeSliceAttemptCount |
            ": " | toString(#(attemptData#"AcceptedPoints")) |
            " accepted points");
        ));
    degreeSlicePoints := degreeSliceData#"AcceptedPoints";
    degreeSliceMultiplicities := degreeSliceData#"ClusterMultiplicities";
    if #degreeSlicePoints == 0 then error(
        "all generic degree-slice attempts were empty");
    D := #degreeSlicePoints;

    projectionForms := if o.ProjectionForms === null then
        randomLinearForms(R,d,o.ProjectionSeed,
            o.LinearFormCoefficientBound)
        else toList o.ProjectionForms;
    if #projectionForms != d then error(
        "ProjectionForms must contain d linear forms");
    primitiveForm := if o.PrimitiveElement === null then
        first randomLinearForms(R,1,o.PrimitiveElementSeed,
            o.LinearFormCoefficientBound)
        else o.PrimitiveElement;
    if ring primitiveForm =!= R then error(
        "PrimitiveElement must belong to the input ring");
    primitiveCoefficients := apply(n, i ->
        lift(coefficient((gens R)#i,primitiveForm),QQ));

    suppliedTrainingPoints := if o.TrainingSamplePoints === null then {}
        else toList o.TrainingSamplePoints;
    suppliedValidationPoints := if o.ValidationSamplePoints === null then {}
        else toList o.ValidationSamplePoints;
    setRandomSeed o.SampleSeed;
    trainingSamples := {};
    rejectedSamples := {};
    usedPoints := {};
    attempts := 0;
    m := null;
    N := binomial(d+D,d);
    while #trainingSamples < N and attempts < o.MaximumFiberAttempts do (
        suppliedPoint := attempts < #suppliedTrainingPoints;
        automaticAttempt := attempts-#suppliedTrainingPoints;
        useIntegerPoint := if suppliedPoint then
            all(suppliedTrainingPoints#attempts, a -> class a === ZZ)
            else o.IntegerSamplesFirst
                and automaticAttempt < o.IntegerSampleAttempts;
        parameterPoint := if suppliedPoint then
            suppliedTrainingPoints#attempts
            else if useIntegerPoint then
                randomIntegerParameterPoint(d,o.SampleIntegerBound)
            else randomRationalParameterPoint(d,o.SampleNumeratorBound,
                o.SampleDenominatorBound);
        sampleKind := if useIntegerPoint then "Integer" else "Rational";
        attempts = attempts+1;
        if member(parameterPoint,usedPoints) then continue;
        usedPoints = append(usedPoints,parameterPoint);
        H := ideal apply(d, j -> projectionForms#j-parameterPoint#j);
        fiber := try numericalGeometricFiber(I,d,H,squareSubsystem,
            primitiveCoefficients,m,o) else null;
        if fiber === null then (
            rejectedSamples = append(rejectedSamples,new HashTable from {
                "ParameterPoint" => parameterPoint,
                "Hyperplanes" => H,
                "SampleKind" => sampleKind,
                "Stage" => "TrainingFiber"
                });
            if o.PrintResults then print("rejected training fiber at " |
                toString parameterPoint);
            ) else (
            if m === null then (
                m = first degree(fiber#"f");
                if m <= 0 or m > D then error(
                    "the general fiber degree is incompatible with D");
                if o.PrintResults then print(
                    "geometric-resolution parameters: D = " |
                    toString D | ", d = " | toString d |
                    ", m = " | toString m);
                );
            trainingSamples = append(trainingSamples,merge(fiber,
                new HashTable from {
                    "ParameterPoint" => parameterPoint,
                    "SampleKind" => sampleKind,
                    "SquareSubsystem" => squareSubsystem
                    },(a,b) -> b));
            if o.TrainingCheckpointPath =!= null then
                saveGeometricPolynomialTrainingCheckpoint(
                    o.TrainingCheckpointPath,new HashTable from {
                        "D" => D, "m" => m, "N" => N,
                        "CoefficientDegreeBounds" => apply(m, r -> D-r),
                        "DegreeSliceForms" => degreeSliceForms,
                        "DegreeSlicePoint" => degreeSlicePoint,
                        "DegreeSliceHyperplanes" => degreeSliceHyperplanes,
                        "DegreeSlicePoints" => degreeSlicePoints,
                        "SquareSubsystem" => squareSubsystem,
                        "ProjectionForms" => projectionForms,
                        "PrimitiveElement" => primitiveForm,
                        "TrainingSamples" => trainingSamples,
                        "RejectedSamples" => rejectedSamples
                        });
            if o.PrintResults then print("accepted training fiber " |
                toString(#trainingSamples) | "/" | toString N |
                " at " | toString parameterPoint);
            );
        );
    if #trainingSamples != N then error(
        "could not compute enough generic training fibers");
    coefficientDegreeBounds := apply(m, r -> D-r);
    Y := parameterPolynomialRing d;
    polynomialResult := assembleBoundedGeometricPolynomial(d,D,m,
        projectionForms,primitiveForm,Y,trainingSamples);
    if polynomialResult === null then error(
        "dense polynomial interpolation failed; choose new sample points");

    validationFibers := {};
    validationResiduals := {};
    validationRejected := {};
    validationAttempts := 0;
    while #validationFibers < o.ValidationSamples
    and validationAttempts < o.MaximumFiberAttempts do (
        parameterPoint := if validationAttempts < #suppliedValidationPoints
            then suppliedValidationPoints#validationAttempts else
            randomRationalParameterPoint(d,o.SampleNumeratorBound,
                o.SampleDenominatorBound);
        validationSampleKind := if all(parameterPoint,
            a -> class a === ZZ) then "Integer" else "Rational";
        validationAttempts = validationAttempts+1;
        if member(parameterPoint,usedPoints) then continue;
        usedPoints = append(usedPoints,parameterPoint);
        H := ideal apply(d, j -> projectionForms#j-parameterPoint#j);
        fiber := try numericalGeometricFiber(I,d,H,squareSubsystem,
            primitiveCoefficients,m,o) else null;
        if fiber === null then (
            validationRejected = append(validationRejected,
                new HashTable from {
                    "ParameterPoint" => parameterPoint,
                    "Hyperplanes" => H,
                    "SampleKind" => validationSampleKind,
                    "Stage" => "ValidationFiber"
                    });
            ) else (
            fiber = merge(fiber,new HashTable from {
                "ParameterPoint" => parameterPoint,
                "SampleKind" => validationSampleKind,
                "SquareSubsystem" => squareSubsystem
                },(a,b) -> b);
            residual := geometricPolynomialFiberResidual(
                polynomialResult,fiber);
            validationFibers = append(validationFibers,fiber);
            validationResiduals = append(validationResiduals,residual);
            if o.PrintResults then print("validation fiber " |
                toString(#validationFibers) | "/" |
                toString o.ValidationSamples | " residual = " |
                toString residual);
            );
        );
    if #validationFibers != o.ValidationSamples then error(
        "could not compute enough validation fibers");
    verified := all(validationResiduals,
        residual -> residual < o.ValidationTolerance);
    result := merge(polynomialResult,new HashTable from {
        "InputIdeal" => I,
        "TopDimensionalDegree" => D,
        "FiberDegree" => m,
        "NumberOfTrainingSamples" => N,
        "CoefficientDegreeBounds" => coefficientDegreeBounds,
        "DegreeSliceForms" => degreeSliceForms,
        "DegreeSlicePoint" => degreeSlicePoint,
        "DegreeSliceHyperplanes" => degreeSliceHyperplanes,
        "DegreeSlicePoints" => degreeSlicePoints,
        "DegreeSliceMultiplicities" => degreeSliceMultiplicities,
        "DegreeSliceData" => degreeSliceData,
        "DegreeSliceAttempts" => degreeSliceAttempts,
        "SquareSubsystem" => squareSubsystem,
        "TrainingSamples" => trainingSamples,
        "TrainingSamplePoints" => trainingSamples /
            (sample -> sample#"ParameterPoint"),
        "WorkingIntegerSamplePoints" => select(trainingSamples,
            sample -> sample#"SampleKind" == "Integer") /
                (sample -> sample#"ParameterPoint"),
        "WorkingRationalSamplePoints" => select(trainingSamples,
            sample -> sample#"SampleKind" == "Rational") /
                (sample -> sample#"ParameterPoint"),
        "RejectedSamples" => rejectedSamples,
        "ValidationFibers" => validationFibers,
        "ValidationSamplePoints" => validationFibers /
            (sample -> sample#"ParameterPoint"),
        "ValidationResiduals" => validationResiduals,
        "RejectedValidationSamples" => validationRejected,
        "ValidationTolerance" => o.ValidationTolerance,
        "Verified" => verified,
        "FiberSolver" => "Numerical",
        "Timings" => new HashTable from {
            "Total" => cpuTime()-totalStart
            }
        },(a,b) -> b);
    if o.PrintResults then (
        print("coefficient degree bounds = " |
            toString coefficientDegreeBounds);
        print("training sample count N = " | toString N);
        print("f = " | toString(result#"f"));
        print("validated = " | toString verified);
        );
    result
    );

saveGeometricPolynomialBookkeeping = (result,path) -> (
    output := openOut path;
    output << "Geometric polynomial run bookkeeping" << endl;
    output << "D = " << toString(result#"TopDimensionalDegree") << endl;
    output << "m = " << toString(result#"FiberDegree") << endl;
    output << "N = " << toString(result#"NumberOfTrainingSamples") << endl;
    output << "coefficient degree bounds (c_0,...,c_{m-1}) = " <<
        toString(result#"CoefficientDegreeBounds") << endl;
    output << "degree-slice forms = " <<
        toString(result#"DegreeSliceForms") << endl;
    output << "degree-slice point = " <<
        toString(result#"DegreeSlicePoint") << endl;
    output << "degree-slice hyperplanes = " <<
        toString((result#"DegreeSliceHyperplanes")_*) << endl;
    output << "degree-slice accepted path-cluster counts = " <<
        toString(result#"DegreeSliceMultiplicities") << endl;
    output << "degree-slice numerical points = " <<
        toString((result#"DegreeSlicePoints") / coordinates) << endl;
    output << "all degree-slice attempts" << endl;
    scan(#(result#"DegreeSliceAttempts"), i -> (
        attempt := (result#"DegreeSliceAttempts")#i;
        output << "  attempt " << toString(i+1) << endl;
        output << "    forms = " << toString(attempt#"Forms") << endl;
        output << "    parameter point = " <<
            toString(attempt#"ParameterPoint") << endl;
        output << "    hyperplanes = " <<
            toString((attempt#"Hyperplanes")_*) << endl;
        output << "    accepted point count = " <<
            toString(attempt#"AcceptedPointCount") << endl;
        ));
    output << "square subsystem = " <<
        toString((result#"SquareSubsystem")_*) << endl;
    output << "projection forms y = " <<
        toString(result#"ProjectionForms") << endl;
    output << "primitive form ell = " <<
        toString(result#"PrimitiveElement") << endl;
    output << "working integer sample points = " <<
        toString(result#"WorkingIntegerSamplePoints") << endl;
    output << "working rational fallback points = " <<
        toString(result#"WorkingRationalSamplePoints") << endl;
    output << endl << "Training fibers" << endl;
    scan(#(result#"TrainingSamples"), i -> (
        sample := (result#"TrainingSamples")#i;
        output << "sample " << toString(i+1) << endl;
        output << "  parameter point = " <<
            toString(sample#"ParameterPoint") << endl;
        output << "  sample kind = " <<
            toString(sample#"SampleKind") << endl;
        output << "  hyperplanes = " <<
            toString((sample#"FiberHyperplanes")_*) << endl;
        output << "  numerical points = " <<
            toString((sample#"FiberPoints") / coordinates) << endl;
        output << "  RUR f = " << toString(sample#"f") << endl;
        output << "  RUR coefficients (constant first) = " <<
            toString(sample#"fCoefficients") << endl;
        output << "  maximum RUR root residual = " <<
            toString(sample#"MaximumRURRootResidual") << endl;
        output << "  symbolically verified modulo f = " <<
            toString(sample#"SymbolicallyVerified") << endl;
        output << "  exact substitution remainders = " <<
            toString(sample#"SymbolicVerification"#"Remainders") << endl;
        ));
    output << endl << "Rejected training samples = " <<
        toString(result#"RejectedSamples") << endl;
    output << endl << "Interpolated coefficient polynomials = " <<
        toString(result#"fCoefficientFunctions") << endl;
    output << "Interpolated F(y,T) = " << toString(result#"f") << endl;
    output << endl << "Validation fibers" << endl;
    scan(#(result#"ValidationFibers"), i -> (
        sample := (result#"ValidationFibers")#i;
        output << "validation sample " << toString(i+1) << endl;
        output << "  parameter point = " <<
            toString(sample#"ParameterPoint") << endl;
        output << "  sample kind = " <<
            toString(sample#"SampleKind") << endl;
        output << "  hyperplanes = " <<
            toString((sample#"FiberHyperplanes")_*) << endl;
        output << "  numerical points = " <<
            toString((sample#"FiberPoints") / coordinates) << endl;
        output << "  independently reconstructed RUR f = " <<
            toString(sample#"f") << endl;
        output << "  symbolically verified modulo f = " <<
            toString(sample#"SymbolicallyVerified") << endl;
        output << "  exact substitution remainders = " <<
            toString(sample#"SymbolicVerification"#"Remainders") << endl;
        output << "  root residual = " <<
            toString((result#"ValidationResiduals")#i) << endl;
        ));
    output << "rejected validation samples = " <<
        toString(result#"RejectedValidationSamples") << endl;
    output << "validation tolerance = " <<
        toString(result#"ValidationTolerance") << endl;
    output << "verified = " << toString(result#"Verified") << endl;
    output << "timings = " << toString(result#"Timings") << endl;
    close output;
    path
    );

saveGeometricPolynomialWorkingPoints = (result,path,symbolName) -> (
    output := openOut path;
    output << "-- Symbolically verified sample points from a completed run."
        << endl;
    output << symbolName << " = " <<
        toString(result#"TrainingSamplePoints") << ";" << endl;
    output << (symbolName | "Integer") << " = " <<
        toString(result#"WorkingIntegerSamplePoints") << ";" << endl;
    output << (symbolName | "Rational") << " = " <<
        toString(result#"WorkingRationalSamplePoints") << ";" << endl;
    close output;
    path
    );

topDimensionalGeometricResolution = method(Options => {
    GeometricDegree => null,
    ProjectionForms => null, PrimitiveElement => null,
    ProjectionSeed => 314159, PrimitiveElementSeed => 271828,
    LinearFormCoefficientBound => 13,
    InterpolationDegreeBound => 6, InterpolationValidationSamples => 3,
    AssumePolynomialCoefficients => false,
    SampleSeed => 161803, SampleNumeratorBound => 97,
    SampleDenominatorBound => 89,
    MaximumFiberAttempts => 500,
    RelationScale => 10^60, RelationTolerance => 10^(-12),
    RelationMaxHeight => 10^30, SolvePrecision => 100,
    RefinementBits => 300, RefinementTolerance => 10^(-70),
    RefinementIterations => 60, ClusterTolerance => 10^(-6),
    CandidateTolerance => 10^(-10), AcceptanceTolerance => 10^(-45),
    DecompositionSoftware => M2engine,
    EquationSeed => 1, EquationCoefficientBound => 5,
    PrintResults => true
    });

topDimensionalGeometricResolution (Ideal,ZZ) := o -> (I,d) -> (
    totalStart := cpuTime();
    R := ring I;
    n := numgens R;
    if coefficientRing R =!= QQ then
        error "topDimensionalGeometricResolution expects an ideal over QQ";
    if d < 0 or d > n then error "the supplied dimension is outside the ambient range";
    D := o.GeometricDegree;
    if D =!= null and (class D =!= ZZ or D <= 0) then
        error "GeometricDegree must be a positive integer";
    projectionForms := if o.ProjectionForms === null then
        randomLinearForms(R,d,o.ProjectionSeed,o.LinearFormCoefficientBound)
        else toList o.ProjectionForms;
    if #projectionForms != d or any(projectionForms, h -> ring h =!= R
        or first degree h != 1 or coefficient(1_R,h) != 0) then
        error "ProjectionForms must be d homogeneous linear forms in the input ring";
    primitiveForm := if o.PrimitiveElement === null then
        first randomLinearForms(R,1,o.PrimitiveElementSeed,
            o.LinearFormCoefficientBound)
        else o.PrimitiveElement;
    if ring primitiveForm =!= R or first degree primitiveForm != 1
    or coefficient(1_R,primitiveForm) != 0 then
        error "PrimitiveElement must be a homogeneous linear form in the input ring";
    primitiveCoefficients := apply(n, i ->
        lift(coefficient((gens R)#i,primitiveForm),QQ));
    squareSubsystem := randomSquareSubsystem(I,d,o.EquationSeed,
        o.EquationCoefficientBound);
    Y := parameterPolynomialRing d;
    samples := {};
    badFibers := {};
    usedPoints := {};
    setRandomSeed o.SampleSeed;
    answer := null;
    interpolationDegree := 0;
    attempts := 0;
    while answer === null
    and interpolationDegree <= o.InterpolationDegreeBound
    and attempts < o.MaximumFiberAttempts do (
        monomialCount := #flatten entries basis(0,interpolationDegree,Y);
        requiredSamples := (if o.AssumePolynomialCoefficients then
            monomialCount else 2*monomialCount-1) +
                o.InterpolationValidationSamples;
        while #samples < requiredSamples
        and attempts < o.MaximumFiberAttempts do (
            parameterPoint := randomRationalParameterPoint(d,
                o.SampleNumeratorBound,o.SampleDenominatorBound);
            if member(parameterPoint,usedPoints) then attempts = attempts+1
            else (
                usedPoints = append(usedPoints,parameterPoint);
                attempts = attempts+1;
                H := ideal apply(d, j -> projectionForms#j-parameterPoint#j);
                fiber := try numericalGeometricFiber(I,d,H,squareSubsystem,
                    primitiveCoefficients,D,o) else null;
                if fiber === null then
                    (
                    badFibers = append(badFibers,parameterPoint);
                    if o.PrintResults then print("fiber attempt " |
                        toString attempts | " rejected at " |
                        toString parameterPoint);
                    )
                else (
                    if D === null then D = first degree(fiber#"f");
                    samples = append(samples,merge(fiber,
                        new HashTable from {"ParameterPoint" => parameterPoint},
                        (a,b) -> b));
                    if o.PrintResults then print("fiber attempt " |
                        toString attempts | ": accepted " |
                        toString(#samples) | "/" |
                        toString requiredSamples);
                    );
                );
            );
        if #samples >= requiredSamples then (
            candidate := assembleGeometricResolution(I,d,D,
                projectionForms,primitiveForm,Y,samples,
                interpolationDegree,o.InterpolationValidationSamples);
            if candidate =!= null then (
                verification := verifyGeometricResolution candidate;
                if verification#"Verified" then answer = merge(candidate,
                    new HashTable from {
                        "Verification" => verification,
                        "Verified" => true,
                        "Samples" => samples,
                        "BadFibers" => badFibers,
                        "InterpolationDegree" => interpolationDegree,
                        "FiberSolver" => "Numerical",
                        "SquareSubsystem" => squareSubsystem,
                        "Timings" => new HashTable from {
                            "Total" => cpuTime()-totalStart}
                        },(a,b) -> b);
                );
            );
        interpolationDegree = interpolationDegree+1;
        );
    if answer === null then error(
        "geometric-resolution interpolation failed; increase " |
        "InterpolationDegreeBound or MaximumFiberAttempts");
    if o.PrintResults then (
        print("top-dimensional geometric resolution: dimension " |
            toString d | ", degree " | toString D);
        print("projection forms = " | toString projectionForms);
        print("primitive element = " | toString primitiveForm);
        print("f = " | toString(answer#"f"));
        scan(n, i -> print("g_" | toString(i+1) | " = " |
            toString((answer#"NumeratorPolynomials")#i)));
        print("exactly verified = " | toString(answer#"Verified"));
        );
    answer
    );

geometricResolution = topDimensionalGeometricResolution;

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

testGeometricPolynomialToyExamples = () -> (
    R1 := QQ[toyGeometricX,toyGeometricY];
    x1 := (gens R1)#0;
    y1 := (gens R1)#1;
    I1 := ideal(y1-x1^2);
    points1 := {{1/2},{2/3},{-3/5},{5/7},{-7/11}};
    samples1 := apply(points1, a -> computeGeometricResolutionFiber(
        I1,1,{{y1},x1,a},GeometricDegree => 2,EquationSeed => 17,
        RelationScale => 10^40,PrintResults => false));
    assert(all(samples1, s -> s =!= null));
    Y1 := QQ[toyGeometricParameter];
    u := (gens Y1)#0;
    parabolaResult := assembleGeometricPolynomial(1,2,{y1},x1,Y1,
        samples1,2,2);
    assert(parabolaResult =!= null);
    assert(parabolaResult#"fCoefficientFunctions" == {-u,0});

    R2 := QQ[toyRationalX,toyRationalY];
    x2 := (gens R2)#0;
    y2 := (gens R2)#1;
    I2 := ideal(y2*x2^2+x2+1);
    points2 := {{1/2},{2/3},{-3/5},{5/7},{-7/11},{11/13}};
    samples2 := apply(points2, a -> computeGeometricResolutionFiber(
        I2,1,{{y2},x2,a},GeometricDegree => 2,EquationSeed => 17,
        RelationScale => 10^40,PrintResults => false));
    assert(all(samples2, s -> s =!= null));
    Y2 := QQ[toyRationalParameter];
    v := (gens Y2)#0;
    rationalResult := assembleGeometricPolynomial(1,2,{y2},x2,Y2,
        samples2,1,2);
    assert(rationalResult =!= null);
    assert(rationalResult#"fCoefficientFunctions" == {1/v,1/v});
    print "geometric-polynomial toy tests completed";
    new HashTable from {
        "Parabola" => parabolaResult,
        "RationalCoefficientCurve" => rationalResult
        }
    );

testExamples = () -> new HashTable from {
    "ToyExamples" => testToyExamples(),
    "GeometricPolynomialToyExamples" => testGeometricPolynomialToyExamples(),
    "Sys2449" => testSys2449EquidimensionalComponents(),
    "Steiner" => testSteiner(),
    "SteinerRecorded" => testSteinerRecordedRUR()
    };

end;

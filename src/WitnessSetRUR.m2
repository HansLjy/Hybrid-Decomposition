newPackage(
    "WitnessSetRUR",
    Version => "1.0",
    Headline => "rational univariate representations from witness sets",
    PackageImports => {
        "LLLKernel",
        "NumericalWitnessSet",
        "NumericalAlgebraicGeometry"
        }
    )

export {
    "witnessSetRUR",
    "verifyRUR",
    "RefineWitnessPoints",
    "LinearFormSeed",
    "LinearFormCoefficientBound",
    "LinearFormAttempts",
    "LinearFormCoefficients",
    "ComputeSliceMultiplicities"
    }

relationOptions = (M,o) -> integerRelations(M,
    RelationScale => o.RelationScale,
    RelationTolerance => o.RelationTolerance,
    RelationMaxHeight => o.RelationMaxHeight);

relativeRelationResidual = (M,c) -> max apply(numrows M, i -> (
    value := sum(numcols M, j -> M_(i,j) * c#j);
    scale := 1 + sum(numcols M, j -> abs(M_(i,j)) * abs(c#j));
    abs(value) / scale
    ));

univariatePolynomialRing = coefficientField -> (
    univariateSymbol := getSymbol "T";
    coefficientField(monoid[{univariateSymbol},
        MonomialOrder => GRevLex])
    );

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

findSeparatingLinearForm = (witnessPoints,multiplicities,o) -> (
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

chooseSeparatingLinearForm = method(Options => {
    LinearFormSeed => 29,
    LinearFormCoefficientBound => 13,
    LinearFormAttempts => 100,
    ClusterTolerance => 10^(-6)
    });

chooseSeparatingLinearForm WitnessSet := o -> W -> (
    witnessPoints := toList points W;
    if #witnessPoints == 0 then
        error "cannot choose a linear form for an empty witness set";
    multiplicities := toList(witnessPoints / pointMultiplicity);
    (coefficients,values,clusters) :=
        findSeparatingLinearForm(witnessPoints,multiplicities,o);
    R := ring first equations W;
    new HashTable from {
        "LinearForm" => sum(numgens R, i -> coefficients#i*(gens R)#i),
        "LinearFormCoefficients" => coefficients,
        "ProjectedValues" => values,
        "Clusters" => clusters
        }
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

witnessSetRUR = method(Options => {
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

witnessSetRUR (WitnessSet,PolynomialRing) := o -> (W,inputRing) -> (
    (refinedW,cachedMultiplicities,singularFlags) := prepareWitnessSet(W,o);
    witnessPoints := toList points refinedW;
    (sliceMultiplicities,rawSliceSolutions,clusteredSliceSolutions) :=
        if o.ComputeSliceMultiplicities then
            sliceSolutionsWithMultiplicity(refinedW,singularFlags,o)
        else (toList apply(#witnessPoints, i -> 1),{},{});
    (linearCoefficients,values,clusters) :=
        if o.LinearFormCoefficients === null then
            findSeparatingLinearForm(witnessPoints,sliceMultiplicities,o)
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

-- Shared numerical and exact verification helpers
-----------------------------------------------------------------------------

verifySingleRUR = (system,result) -> (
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

verifyRUR = method();

verifyRUR (Ideal,HashTable) := (I,result) ->
    verifySingleRUR(I,result);

verifyRUR (Ideal,Ideal,HashTable) := (I,H,result) -> (
    if ring I =!= ring H then
        error "the system and hyperplanes must belong to the same ring";
    systemVerification := verifySingleRUR(I,result);
    sliceVerification := verifySingleRUR(I_* | H_*,result);
    new HashTable from {
        "Verified" => systemVerification#"Verified"
            and sliceVerification#"Verified",
        "SystemVerification" => systemVerification,
        "SliceVerification" => sliceVerification
        }
    );

end;

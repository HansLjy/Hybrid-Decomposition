newPackage(
    "NumericalWitnessSet",
    Version => "1.0",
    Headline => "numerical intersections with rational hyperplanes",
    PackageImports => {"NumericalAlgebraicGeometry"}
    )

export {
    "numericalWitnessSet",
    "randomHyperplanes",
    "SquareSubsystem",
    "SolvePrecision",
    "RefinementBits",
    "RefinementTolerance",
    "RefinementIterations",
    "ClusterTolerance",
    "CandidateTolerance",
    "AcceptanceTolerance",
    "DecompositionSoftware",
    "EquationSeed",
    "EquationCoefficientBound",
    "PrintResults"
    }

pointMultiplicity = p ->
    if p.cache.?Multiplicity then p.cache.Multiplicity else 1;

polynomialResidual = (f,p) -> (
    R := ring f;
    z := coordinates p;
    abs sub(f,apply(numgens R, i -> (gens R)#i => z#i))
    );

randomHyperplanes = (R,count,seed,coefficientBound) -> (
    setRandomSeed seed;
    variables := gens R;
    ideal apply(count, j ->
        sum(numgens R, i ->
            random(-coefficientBound,coefficientBound)*variables#i)
        + random(-coefficientBound,coefficientBound))
    );

randomSquareSubsystem = (I,dimension,seed,coefficientBound) -> (
    R := ring I;
    numberOfEquations := numgens R-dimension;
    inputPolynomials := I_*;
    if numberOfEquations == 0 then return ideal 0_R;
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

numericalWitnessSet = method(Options => {
    SquareSubsystem => null,
    SolvePrecision => 100,
    RefinementBits => 300,
    RefinementTolerance => 10^(-70),
    RefinementIterations => 60,
    ClusterTolerance => 10^(-6),
    CandidateTolerance => 10^(-10),
    AcceptanceTolerance => 10^(-45),
    DecompositionSoftware => M2engine,
    EquationSeed => 1,
    EquationCoefficientBound => 5
    });

numericalWitnessSet (Ideal,Ideal) := o -> (I,H) -> (
    R := ring I;
    if coefficientRing R =!= QQ then
        error "numericalWitnessSet expects an ideal over QQ";
    if ring H =!= R then
        error "the ideal and hyperplanes must belong to the same ring";
    d := numgens H;
    if d > numgens R or any(H_*, h -> first degree h != 1) then
        error "the slice must contain at most one linear form per variable";
    squareSubsystem := if o.SquareSubsystem === null then
        randomSquareSubsystem(I,d,o.EquationSeed,o.EquationCoefficientBound)
        else o.SquareSubsystem;
    if class squareSubsystem =!= Ideal or ring squareSubsystem =!= R then
        error "SquareSubsystem must be an ideal in the input ring";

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
            polynomialResidual(f,lifted#i) < o.CandidateTolerance));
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
            polynomialResidual(f,refined#i) < o.AcceptanceTolerance));
    accepted := apply(acceptedIndices, i -> refined#i);
    multiplicities := apply(acceptedIndices, i ->
        candidateMultiplicities#i);
    W := witnessSet(I,H,accepted);
    new HashTable from {
        "WitnessSet" => W,
        "Hyperplanes" => H,
        "SquareSubsystem" => squareSubsystem,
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

end;

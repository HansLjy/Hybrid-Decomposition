newPackage(
    "DimensionDegree",
    Version => "1.0",
    Headline => "numerical dimension and degree from random slices",
    PackageImports => {"NumericalWitnessSet", "NumericalAlgebraicGeometry"}
    )

export {
    "numericalDegree",
    "DimensionAttempts",
    "HyperplaneSeed",
    "HyperplaneCoefficientBound"
    }

numericalDegree = method(Options => {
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

numericalDegree (Ideal,Ideal) := o -> (I,H) -> (
    sliceData := numericalWitnessSet(I,H,
        SquareSubsystem => o.SquareSubsystem,
        SolvePrecision => o.SolvePrecision,
        RefinementBits => o.RefinementBits,
        RefinementTolerance => o.RefinementTolerance,
        RefinementIterations => o.RefinementIterations,
        ClusterTolerance => o.ClusterTolerance,
        CandidateTolerance => o.CandidateTolerance,
        AcceptanceTolerance => o.AcceptanceTolerance,
        DecompositionSoftware => o.DecompositionSoftware,
        EquationSeed => o.EquationSeed,
        EquationCoefficientBound => o.EquationCoefficientBound);
    merge(sliceData,new HashTable from {
        "Dimension" => numgens H,
        -- The clustered multiplicities count paths of the auxiliary square
        -- subsystem.  Several paths can converge to one reduced witness
        -- point, so they do not determine the reduced geometric degree.
        "Degree" => #(sliceData#"AcceptedPoints")
        },(a,b) -> b)
    );

numericalDimensionAndDegree = method(Options => {
    DimensionAttempts => 3,
    HyperplaneSeed => 104729,
    HyperplaneCoefficientBound => 13,
    SolvePrecision => 100,
    RefinementBits => 300,
    RefinementTolerance => 10^(-70),
    RefinementIterations => 60,
    ClusterTolerance => 10^(-6),
    CandidateTolerance => 10^(-10),
    AcceptanceTolerance => 10^(-45),
    DecompositionSoftware => M2engine,
    EquationSeed => 1,
    EquationCoefficientBound => 5,
    PrintResults => false
    });

numericalDimensionAndDegree Ideal := o -> I -> (
    if o.DimensionAttempts <= 0 then
        error "DimensionAttempts must be positive";
    R := ring I;
    answer := null;
    scan(reverse toList(0..numgens R), d -> (
        if answer === null then (
            successfulSlices := {};
            scan(o.DimensionAttempts, attempt -> (
                H := randomHyperplanes(R,d,
                    o.HyperplaneSeed+(numgens R+1)*attempt+d,
                    o.HyperplaneCoefficientBound);
                sliceResult := try numericalDegree(I,H,
                    SolvePrecision => o.SolvePrecision,
                    RefinementBits => o.RefinementBits,
                    RefinementTolerance => o.RefinementTolerance,
                    RefinementIterations => o.RefinementIterations,
                    ClusterTolerance => o.ClusterTolerance,
                    CandidateTolerance => o.CandidateTolerance,
                    AcceptanceTolerance => o.AcceptanceTolerance,
                    DecompositionSoftware => o.DecompositionSoftware,
                    EquationSeed => o.EquationSeed+attempt,
                    EquationCoefficientBound => o.EquationCoefficientBound)
                    else null;
                if sliceResult =!= null and sliceResult#"Degree" > 0 then
                    successfulSlices = append(successfulSlices,sliceResult);
                ));
            if #successfulSlices > 0 then (
                best := fold(drop(successfulSlices,1),first successfulSlices,
                    (candidate,current) ->
                        if candidate#"Degree" > current#"Degree"
                        then candidate else current);
                answer = merge(best,new HashTable from {
                    "Dimension" => d,
                    "SuccessfulSlices" => successfulSlices
                    },(a,b) -> b);
                if o.PrintResults then print(
                    "numerical dimension = " | toString d |
                    ", degree = " | toString(answer#"Degree"));
                );
            );
        ));
    if answer === null then
        error "could not find a nonempty zero-dimensional random slice";
    answer
    );

end;

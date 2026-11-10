testSteinerGeometricPolynomialFromScratch = () -> (
    load "examples/steiner.m2";
    projectionForms := {
        3*z3+3*z4+z5+5*z6,
        5*z2+3*z3-4*z4+z5-3*z6
        };
    primitiveElement := -12*z2+z3+z4-12*z5-11*z6;
    trainingPoints := {
        {2,-3},
        {3,-3}, {2,-2},
        {4,-3}, {3,-2}, {2,-1},
        {5,-3}, {4,-2}, {3,-1}, {2,0},
        {6,-3}, {5,-2}, {4,-1}, {3,0}, {2,1}
        };
    validationPoints := {{7,2},{-2,5},{8,-4},{-3,-5}};

    result := topDimensionalGeometricPolynomial(
        SteinerIdeal,
        SteinerDimension,
        DegreeSliceForms => projectionForms,
        DegreeSlicePoint => first trainingPoints,
        ProjectionForms => projectionForms,
        PrimitiveElement => primitiveElement,
        TrainingSamplePoints => trainingPoints,
        IntegerSampleAttempts => 0,
        ValidationSamplePoints => validationPoints,
        ValidationSamples => 4,
        ValidationTolerance => 10^(-18),
        EquationSeed => 271828,
        RelationScale => 10^60,
        PrintResults => true);

    assert(result#"TopDimensionalDegree" == 4);
    assert(result#"FiberDegree" == 4);
    assert(result#"NumberOfTrainingSamples" == 15);
    assert(result#"CoefficientDegreeBounds" == {4,3,2,1});
    assert(#(result#"TrainingSamples") == 15);
    assert(#(result#"ValidationFibers") == 4);
    assert(all(result#"TrainingSamples", sample ->
        sample#"SymbolicallyVerified"));
    assert(all(result#"ValidationFibers", sample ->
        sample#"SymbolicallyVerified"));
    assert(result#"Verified");
    result
    );

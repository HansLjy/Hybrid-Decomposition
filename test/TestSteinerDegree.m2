testSteinerDegree = () -> (
    load "examples/steiner.m2";
    sliceForms := {
        3*z3+3*z4+z5+5*z6,
        5*z2+3*z3-4*z4+z5-3*z6
        };
    slicePoint := {2,-3};
    hyperplanes := ideal apply(SteinerDimension, j ->
        sliceForms#j-slicePoint#j);

    result := numericalDegree(
        SteinerIdeal,
        hyperplanes,
        EquationSeed => 271828);

    assert(#(result#"AcceptedPoints") == 4);
    assert(degree(result#"WitnessSet") == 4);
    assert(result#"Degree" == 4);
    result
    );

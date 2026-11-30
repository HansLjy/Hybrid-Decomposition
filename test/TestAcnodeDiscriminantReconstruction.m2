testAcnodeDiscriminantReconstruction = {LandauMaxLineAttempts => 4} >> opts -> () -> (
    load "examples/LandauDiscriminants.m2";
    R := LandauAcnodeFull;
    toFullRing := map(R,LandauAcnodeRing,{sa,ta,Ma,ma,0,0,0,0});
    expected := toFullRing(LandauAcnodeDelta1*LandauAcnodeDelta2);
    d := first degree expected;
    g := aa1*aa2*aa3*aa4*aa5*LandauAcnodeFullU;

    result := reconstructLandauDiscriminant(LandauAcnodeFullF,g,
        {aa5,aa1,aa2,aa3,aa4},{ta,sa,Ma,ma},d,
        LandauLineCoefficientBound => 9,
        LandauMaxLineAttempts => opts.LandauMaxLineAttempts);

    A := result#"EvaluationMatrix";
    << "Acnode degree " << d << ", " << #(result#"Lines") << " lines, "
        << numrows A << " samples, " << numcols A << " columns" << endl;
    assert(numcols A == binomial(d+3,d));
    assert(numrows A == #(result#"Samples"));
    recovered := result#"Polynomial";
    if recovered === null then error "Acnode reconstruction did not stabilize within the line budget";
    if recovered*leadCoefficient expected != expected*leadCoefficient recovered then
        error "the reconstructed equation differs from the known Acnode discriminant";
    result
    );

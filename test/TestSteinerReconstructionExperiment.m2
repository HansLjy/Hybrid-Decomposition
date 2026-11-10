-- Compare the simultaneous LLL and coefficientwise reconstructions of the
-- Steiner fiber polynomial at (y1,y2) = (0,-5).

needsPackage "NumericalAlgebraicGeometry";

multiplyByLinearFactor = (coefficients,beta) -> (
    apply(#coefficients+1, i ->
        (if i < #coefficients then -beta*coefficients#i else 0*beta)
        +(if i > 0 then coefficients#(i-1) else 0*beta))
    );

approximateMonicCoefficients = roots -> (
    if #roots == 0 then return {1};
    coefficients := {1+0*first roots};
    scan(roots, beta ->
        coefficients = multiplyByLinearFactor(coefficients,beta));
    coefficients
    );

boundedRationalReconstruction = (value,denominatorBound) -> (
    x := realPart value;
    bestDenominator := 1;
    bestNumerator := round x;
    bestError := abs(x-bestNumerator);
    for q from 2 to denominatorBound do (
        p := round(q*x);
        candidateError := abs(x-p/q);
        if candidateError < bestError then (
            bestNumerator = p;
            bestDenominator = q;
            bestError = candidateError;
            );
        );
    reconstructed := bestNumerator/bestDenominator;
    new HashTable from {
        "Value" => reconstructed,
        "Numerator" => numerator reconstructed,
        "Denominator" => denominator reconstructed,
        "Error" => abs(value-reconstructed)
        }
    );

primitiveIntegerPolynomialFromRationals = rationalCoefficients -> (
    commonDenominator := fold(rationalCoefficients / denominator,lcm);
    integerCoefficients := apply(rationalCoefficients, c ->
        lift(commonDenominator*c,ZZ));
    nonzeroCoefficients := select(integerCoefficients, c -> c != 0);
    content := fold(nonzeroCoefficients / abs,gcd);
    primitiveCoefficients := integerCoefficients / (c -> c // content);
    if last primitiveCoefficients < 0 then
        primitiveCoefficients = -primitiveCoefficients;
    univariateSymbol := getSymbol "T";
    P := ZZ(monoid[{univariateSymbol}]);
    t := first gens P;
    sum(#primitiveCoefficients, i -> primitiveCoefficients#i*t^i)
    );

primitiveIntegerPolynomialFromIntegers = integerCoefficients -> (
    nonzeroCoefficients := select(integerCoefficients, c -> c != 0);
    content := fold(nonzeroCoefficients / abs,gcd);
    primitiveCoefficients := integerCoefficients / (c -> c // content);
    if last primitiveCoefficients < 0 then
        primitiveCoefficients = -primitiveCoefficients;
    univariateSymbol := getSymbol "T";
    P := ZZ(monoid[{univariateSymbol}]);
    t := first gens P;
    sum(#primitiveCoefficients, i -> primitiveCoefficients#i*t^i)
    );

primitiveExpandedPolynomial = (f,targetRing) -> (
    if f === null then return null;
    sourceVariable := first gens ring f;
    targetVariable := first gens targetRing;
    d := first degree f;
    rationalCoefficients := apply(d+1, i ->
        promote(coefficient(sourceVariable^i,f),QQ));
    commonDenominator := fold(rationalCoefficients / denominator,lcm);
    integerCoefficients := apply(rationalCoefficients, c ->
        lift(commonDenominator*c,ZZ));
    nonzeroCoefficients := select(integerCoefficients, c -> c != 0);
    content := fold(nonzeroCoefficients / abs,gcd);
    primitiveCoefficients := integerCoefficients / (c -> c // content);
    if last primitiveCoefficients < 0 then
        primitiveCoefficients = -primitiveCoefficients;
    sum(#primitiveCoefficients, i ->
        primitiveCoefficients#i*targetVariable^i)
    );

lllPolynomialFromRoots = (roots,relationScale) -> (
    degree := #roots;
    vandermondeMatrix := matrix apply(roots, beta ->
        apply(degree+1, exponent -> beta^exponent));
    relationData := integerRelations(
        vandermondeMatrix,
        RelationScale => relationScale,
        RelationTolerance => 1,
        RelationMaxHeight => 10^100);
    candidates := select(relationData#"FirstScaleRelations", relation ->
        #relation == degree+1 and relation#degree != 0);
    if #candidates == 0 then return new HashTable from {
        "Polynomial" => null,
        "Relation" => null,
        "RelationData" => relationData
        };
    relation := fold(drop(candidates,1),first candidates,
        (candidate,best) ->
            if sum(candidate / (entry -> entry^2))
                < sum(best / (entry -> entry^2))
            then candidate else best);
    new HashTable from {
        "Polynomial" => primitiveIntegerPolynomialFromIntegers relation,
        "Relation" => relation,
        "RelationData" => relationData
        }
    );

compareReconstructionsAtPrecision = (
    accurateProjectedRoots,decimalPlaces,denominatorBound,exactPolynomial) -> (
    projectedRoots := accurateProjectedRoots /
        (beta -> roundComplexToDecimalPlaces(beta,decimalPlaces));
    truncationErrors := apply(#projectedRoots, i ->
        abs(projectedRoots#i-accurateProjectedRoots#i));
    relativeTruncationErrors := apply(#projectedRoots, i ->
        truncationErrors#i/abs(accurateProjectedRoots#i));

    lllResult := lllPolynomialFromRoots(
        projectedRoots,10^decimalPlaces);
    P := ring exactPolynomial;
    t := first gens P;
    rawLLLPolynomial := lllResult#"Polynomial";
    lllPolynomial := primitiveExpandedPolynomial(rawLLLPolynomial,P);
    lllSuccess := if lllPolynomial === null then false
        else lllPolynomial == exactPolynomial;

    approximateCoefficients := approximateMonicCoefficients projectedRoots;
    coefficientReconstructions := apply(approximateCoefficients,
        c -> boundedRationalReconstruction(c,denominatorBound));
    rationalCoefficients := coefficientReconstructions /
        (entry -> entry#"Value");
    rawCoefficientwisePolynomial :=
        primitiveIntegerPolynomialFromRationals rationalCoefficients;
    coefficientwisePolynomial :=
        primitiveExpandedPolynomial(rawCoefficientwisePolynomial,P);
    coefficientwiseSuccess := coefficientwisePolynomial == exactPolynomial;

    new HashTable from {
        "DecimalPlaces" => decimalPlaces,
        "ProjectedRoots" => projectedRoots,
        "RootTruncationErrors" => truncationErrors,
        "RelativeRootTruncationErrors" => relativeTruncationErrors,
        "MaximumRootPerturbation" => max truncationErrors,
        "LLLResult" => lllResult,
        "LLLPolynomial" => lllPolynomial,
        "LLLExactRecovery" => lllSuccess,
        "ApproximateMonicCoefficients" => approximateCoefficients,
        "CoefficientReconstructions" => coefficientReconstructions,
        "RationalCoefficients" => rationalCoefficients,
        "CoefficientwisePolynomial" => coefficientwisePolynomial,
        "CoefficientwiseExactRecovery" => coefficientwiseSuccess
        }
    );

roundComplexToDecimalPlaces = (value,decimalPlaces) -> (
    scale := 10^decimalPlaces;
    realPartAsRational := round(scale*realPart value)/scale;
    imaginaryPartAsRational := round(scale*imaginaryPart value)/scale;
    C := CC_100;
    promote(realPartAsRational,C)
        +promote(imaginaryPartAsRational,C)*promote(ii,C)
    );

testSteinerReconstructionExperiment = () -> (
    load "examples/steiner.m2";

    epsilon := 10^(-22);
    denominatorBound := 5184;
    linearFormCoefficients := {-12,1,1,-12,-11};
    hyperplanes := ideal {
        3*z3+3*z4+z5+5*z6,
        5*z2+3*z3-4*z4+z5-3*z6+5
        };

    sliceData := numericalWitnessSet(
        SteinerIdeal,
        hyperplanes,
        SolvePrecision => 100,
        RefinementBits => 300,
        RefinementTolerance => 10^(-70),
        RefinementIterations => 60,
        CandidateTolerance => 10^(-12),
        AcceptanceTolerance => 10^(-45),
        EquationSeed => 271828);
    W := sliceData#"WitnessSet";
    witnessPoints := toList points W;
    assert(#witnessPoints == 4);

    accurateProjectedRoots := apply(witnessPoints, p ->
        sum(#linearFormCoefficients, i ->
            linearFormCoefficients#i*(coordinates p)#i));
    P := ZZ(monoid[{getSymbol "T"}]);
    T := first gens P;
    exactPolynomial := 5184*T^4+1053632*T^3+33818504*T^2
        -2076341680*T+22158224085;

    precisionSweep := {};
    decimalPlaces := 22;
    firstFailure := null;
    while decimalPlaces >= 1 and firstFailure === null do (
        comparison := compareReconstructionsAtPrecision(
            accurateProjectedRoots,decimalPlaces,denominatorBound,
            exactPolynomial);
        precisionSweep = append(precisionSweep,comparison);
        if not comparison#"LLLExactRecovery"
            or not comparison#"CoefficientwiseExactRecovery" then
                firstFailure = comparison;
        decimalPlaces = decimalPlaces-1;
        );

    initialComparison := first precisionSweep;

    print("Steiner reconstruction experiment at (y1,y2) = (0,-5)");
    print("initial root precision target = " | toString epsilon);
    print("accurate projected roots = " | toString accurateProjectedRoots);
    print("exact polynomial = " | toString exactPolynomial);
    scan(precisionSweep, comparison -> (
        print("decimal places = " |
            toString(comparison#"DecimalPlaces"));
        print("maximum root perturbation = " |
            toString(comparison#"MaximumRootPerturbation"));
        print("LLL primitive polynomial = " |
            toString(comparison#"LLLPolynomial"));
        print("LLL equals exact polynomial = " |
            toString(comparison#"LLLExactRecovery"));
        print("coefficientwise primitive polynomial = " |
            toString(comparison#"CoefficientwisePolynomial"));
        print("coefficientwise equals exact polynomial = " |
            toString(comparison#"CoefficientwiseExactRecovery"));
        ));
    if firstFailure === null then
        print "neither method failed in the tested range"
    else (
        print("first failure at " |
            toString(firstFailure#"DecimalPlaces") |
            " decimal places");
        print("LLL polynomial = " |
            toString(firstFailure#"LLLPolynomial"));
        print("coefficientwise polynomial = " |
            toString(firstFailure#"CoefficientwisePolynomial"));
        );

    new HashTable from {
        "Epsilon" => epsilon,
        "AccurateProjectedRoots" => accurateProjectedRoots,
        "ExactPolynomial" => exactPolynomial,
        "InitialComparison" => initialComparison,
        "PrecisionSweep" => precisionSweep,
        "FirstFailure" => firstFailure
        }
    );

newPackage(
    "TopDimensionalGeometricPolynomial",
    Version => "1.0",
    Headline => "top-dimensional geometric polynomials",
    PackageImports => {
        "LLLKernel",
        "NumericalWitnessSet",
        "DimensionDegree",
        "WitnessSetRUR",
        "NumericalAlgebraicGeometry"
        }
    )

export {
    "topDimensionalGeometricPolynomial",
    "DegreeSliceForms",
    "DegreeSlicePoint",
    "DegreeSliceSeed",
    "DegreeSlicePointSeed",
    "DegreeSliceAttempts",
    "ProjectionForms",
    "PrimitiveElement",
    "ProjectionSeed",
    "PrimitiveElementSeed",
    "TrainingSamplePoints",
    "ValidationSamplePoints",
    "ValidationSamples",
    "ValidationTolerance",
    "SampleSeed",
    "SampleNumeratorBound",
    "SampleDenominatorBound",
    "IntegerSamplesFirst",
    "IntegerSampleAttempts",
    "SampleIntegerBound",
    "MaximumFiberAttempts"
    }

univariatePolynomialRing = coefficientField -> (
    univariateSymbol := getSymbol "T";
    coefficientField(monoid[{univariateSymbol},
        MonomialOrder => GRevLex])
    );

polynomialCoefficients = f -> (
    T := (gens ring f)#0;
    apply(first degree f + 1, i -> coefficient(T^i,f))
    );

evaluateUnivariateAt = (f,beta) -> (
    coefficients := polynomialCoefficients f;
    sum(#coefficients, i -> coefficients#i*beta^i)
    );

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

numericalGeometricFiber = (I,d,H,squareSubsystem,primitiveCoefficients,D,o) -> (
    R := ring I;
    sliceData := numericalWitnessSet(I,H,
        SquareSubsystem => squareSubsystem,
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
    accepted := sliceData#"AcceptedPoints";
    if D =!= null and #accepted != D then (
        if o.PrintResults then print("independent fiber has " |
            toString(#accepted) | " accepted points; expected " | toString D);
        return null;
        );
    fiberDegree := if D === null then #accepted else D;
    if fiberDegree == 0 then return null;
    W := sliceData#"WitnessSet";
    result := witnessSetRUR(W,R,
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
    symbolicVerification := verifyRUR(I,H,result);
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

topDimensionalGeometricPolynomial = method(Options => {
    DegreeSliceForms => null, DegreeSlicePoint => null,
    DegreeSliceSeed => 104729, DegreeSlicePointSeed => 130363,
    DegreeSliceAttempts => 3,
    ProjectionForms => null, PrimitiveElement => null,
    ProjectionSeed => 314159, PrimitiveElementSeed => 271828,
    LinearFormCoefficientBound => 13,
    TrainingSamplePoints => null, ValidationSamplePoints => null,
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
    R := ring I;
    n := numgens R;
    if coefficientRing R =!= QQ then error(
        "topDimensionalGeometricPolynomial expects an ideal over QQ");
    if d < 0 or d > n then error(
        "the supplied dimension is outside the ambient range");
    if o.IntegerSampleAttempts < 0 then error(
        "IntegerSampleAttempts must be nonnegative");
    if o.DegreeSliceAttempts <= 0 then error(
        "DegreeSliceAttempts must be positive");
    degreeSliceAttemptCount := if o.DegreeSliceForms =!= null
        and o.DegreeSlicePoint =!= null then 1 else o.DegreeSliceAttempts;
    degreeSliceAttempts := {};
    degreeSliceData := null;
    degreeSliceForms := null;
    degreeSlicePoint := null;
    degreeSliceHyperplanes := null;
    squareSubsystem := null;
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
        attemptData := numericalDegree(I,attemptHyperplanes,
            SquareSubsystem => squareSubsystem,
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
        if squareSubsystem === null then
            squareSubsystem = attemptData#"SquareSubsystem";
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
    D := degreeSliceData#"Degree";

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
        validationPoint := if validationAttempts < #suppliedValidationPoints
            then suppliedValidationPoints#validationAttempts else
            randomRationalParameterPoint(d,o.SampleNumeratorBound,
                o.SampleDenominatorBound);
        validationSampleKind := if all(validationPoint,
            a -> class a === ZZ) then "Integer" else "Rational";
        validationAttempts = validationAttempts+1;
        if member(validationPoint,usedPoints) then continue;
        usedPoints = append(usedPoints,validationPoint);
        validationHyperplanes := ideal apply(d, j ->
            projectionForms#j-validationPoint#j);
        validationFiber := try numericalGeometricFiber(I,d,
            validationHyperplanes,squareSubsystem,
            primitiveCoefficients,m,o) else null;
        if validationFiber === null then (
            validationRejected = append(validationRejected,
                new HashTable from {
                    "ParameterPoint" => validationPoint,
                    "Hyperplanes" => validationHyperplanes,
                    "SampleKind" => validationSampleKind,
                    "Stage" => "ValidationFiber"
                    });
            ) else (
            validationFiber = merge(validationFiber,new HashTable from {
                "ParameterPoint" => validationPoint,
                "SampleKind" => validationSampleKind,
                "SquareSubsystem" => squareSubsystem
                },(a,b) -> b);
            residual := geometricPolynomialFiberResidual(
                polynomialResult,validationFiber);
            validationFibers = append(validationFibers,validationFiber);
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
        "FiberSolver" => "Numerical"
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

end;

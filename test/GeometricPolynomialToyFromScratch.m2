-- End-to-end tests for the week-4 geometric-polynomial algorithm.
-- Fibers are solved numerically, reconstructed over QQ, and then certified by
-- exact substitution modulo the fiber RUR before interpolation.

path = prepend("src",path);
load "HybridDecomposition.m2";
load "assets/examples/geometric-polynomial-toys.m2";

-- A one-dimensional degree-two curve.  The second proposed integer fiber is
-- the special nonreduced fiber y=0, so it must be rejected; sampling then
-- falls back to rational points.
ToyCurveExample = GeometricPolynomialToyExamples#"Curve";
ToyCurveRing = ToyCurveExample#"Ring";
ToyCurveIdeal = ToyCurveExample#"Ideal";
ToyCurveResult = topDimensionalGeometricPolynomial(
    ToyCurveIdeal,
    ToyCurveExample#"Dimension",
    DegreeSliceForms => ToyCurveExample#"DegreeSliceForms",
    DegreeSlicePoint => ToyCurveExample#"DegreeSlicePoint",
    ProjectionForms => ToyCurveExample#"ProjectionForms",
    PrimitiveElement => ToyCurveExample#"PrimitiveElement",
    TrainingSamplePoints => ToyCurveExample#"TrainingSamplePoints",
    IntegerSampleAttempts => 0,
    ValidationSamplePoints => ToyCurveExample#"ValidationSamplePoints",
    ValidationSamples => 2,
    TrainingCheckpointPath =>
        "tmp/GeometricPolynomialToyCurve.partial.txt",
    PrintResults => true);

assert(ToyCurveResult#"TopDimensionalDegree" ==
    ToyCurveExample#"ExpectedDegree");
assert(ToyCurveResult#"FiberDegree" ==
    ToyCurveExample#"ExpectedFiberDegree");
assert(ToyCurveResult#"NumberOfTrainingSamples" == 3);
assert(ToyCurveResult#"CoefficientDegreeBounds" ==
    ToyCurveExample#"ExpectedCoefficientDegreeBounds");
assert(#(ToyCurveResult#"WorkingIntegerSamplePoints") == 1);
assert(#(ToyCurveResult#"WorkingRationalSamplePoints") == 2);
assert(#(ToyCurveResult#"RejectedSamples") >= 1);
assert(all(ToyCurveResult#"TrainingSamples", sample ->
    sample#"SymbolicallyVerified"));
assert(all(ToyCurveResult#"ValidationFibers", sample ->
    sample#"SymbolicallyVerified"));
ToyCurveY = ToyCurveResult#"ParameterRing";
ToyCurveCoefficients = ToyCurveResult#"fCoefficientFunctions";
assert(ToyCurveCoefficients#0 == -(gens ToyCurveY)#0);
assert(ToyCurveCoefficients#1 == 0);
assert(ToyCurveResult#"Verified");
saveGeometricPolynomialBookkeeping(ToyCurveResult,
    "tmp/GeometricPolynomialToyCurve.txt");
saveGeometricPolynomialWorkingPoints(ToyCurveResult,
    "tmp/GeometricPolynomialToyCurveWorkingPoints.m2",
    "GeometricPolynomialToyCurveWorkingPoints");

-- A two-parameter degree-two surface.  Six integer points are the complete
-- dense interpolation set N=binomial(2+2,2).
ToySurfaceExample = GeometricPolynomialToyExamples#"Surface";
ToySurfaceRing = ToySurfaceExample#"Ring";
ToySurfaceIdeal = ToySurfaceExample#"Ideal";
ToySurfaceResult = topDimensionalGeometricPolynomial(
    ToySurfaceIdeal,
    ToySurfaceExample#"Dimension",
    DegreeSliceForms => ToySurfaceExample#"DegreeSliceForms",
    DegreeSlicePoint => ToySurfaceExample#"DegreeSlicePoint",
    ProjectionForms => ToySurfaceExample#"ProjectionForms",
    PrimitiveElement => ToySurfaceExample#"PrimitiveElement",
    TrainingSamplePoints => ToySurfaceExample#"TrainingSamplePoints",
    IntegerSampleAttempts => 0,
    ValidationSamplePoints => ToySurfaceExample#"ValidationSamplePoints",
    ValidationSamples => 2,
    TrainingCheckpointPath =>
        "tmp/GeometricPolynomialToySurface.partial.txt",
    PrintResults => true);

assert(ToySurfaceResult#"TopDimensionalDegree" ==
    ToySurfaceExample#"ExpectedDegree");
assert(ToySurfaceResult#"FiberDegree" ==
    ToySurfaceExample#"ExpectedFiberDegree");
assert(ToySurfaceResult#"NumberOfTrainingSamples" == 6);
assert(ToySurfaceResult#"CoefficientDegreeBounds" ==
    ToySurfaceExample#"ExpectedCoefficientDegreeBounds");
assert(#(ToySurfaceResult#"WorkingIntegerSamplePoints") == 6);
assert(#(ToySurfaceResult#"WorkingRationalSamplePoints") == 0);
assert(all(ToySurfaceResult#"TrainingSamples", sample ->
    sample#"SymbolicallyVerified"));
assert(all(ToySurfaceResult#"ValidationFibers", sample ->
    sample#"SymbolicallyVerified"));
ToySurfaceY = ToySurfaceResult#"ParameterRing";
ToySurfaceCoefficients = ToySurfaceResult#"fCoefficientFunctions";
assert(ToySurfaceCoefficients#0 ==
    -(gens ToySurfaceY)#0-(gens ToySurfaceY)#1);
assert(ToySurfaceCoefficients#1 == 0);
assert(ToySurfaceResult#"Verified");
saveGeometricPolynomialBookkeeping(ToySurfaceResult,
    "tmp/GeometricPolynomialToySurface.txt");
saveGeometricPolynomialWorkingPoints(ToySurfaceResult,
    "tmp/GeometricPolynomialToySurfaceWorkingPoints.m2",
    "GeometricPolynomialToySurfaceWorkingPoints");

-- The curve (x1-x2*x3, x3^2-x2-1), projected to x1 with primitive
-- element x2.  Elimination predicts T^3+T^2-y_1^2, but the algorithm below
-- reconstructs it only from independently solved and certified fibers.
ToyCubicExample = GeometricPolynomialToyExamples#"CubicCurve";
ToyCubicRing = ToyCubicExample#"Ring";
ToyCubicIdeal = ToyCubicExample#"Ideal";
ToyCubicResult = topDimensionalGeometricPolynomial(
    ToyCubicIdeal,
    ToyCubicExample#"Dimension",
    DegreeSliceForms => ToyCubicExample#"DegreeSliceForms",
    DegreeSlicePoint => ToyCubicExample#"DegreeSlicePoint",
    ProjectionForms => ToyCubicExample#"ProjectionForms",
    PrimitiveElement => ToyCubicExample#"PrimitiveElement",
    TrainingSamplePoints => ToyCubicExample#"TrainingSamplePoints",
    IntegerSampleAttempts => 0,
    ValidationSamplePoints => ToyCubicExample#"ValidationSamplePoints",
    ValidationSamples => 2,
    TrainingCheckpointPath =>
        "tmp/GeometricPolynomialToyCubic.partial.txt",
    PrintResults => true);

assert(ToyCubicResult#"TopDimensionalDegree" ==
    ToyCubicExample#"ExpectedDegree");
assert(ToyCubicResult#"FiberDegree" ==
    ToyCubicExample#"ExpectedFiberDegree");
assert(ToyCubicResult#"NumberOfTrainingSamples" == 4);
assert(ToyCubicResult#"CoefficientDegreeBounds" ==
    ToyCubicExample#"ExpectedCoefficientDegreeBounds");
assert(#(ToyCubicResult#"WorkingIntegerSamplePoints") == 4);
assert(#(ToyCubicResult#"WorkingRationalSamplePoints") == 0);
assert(all(ToyCubicResult#"TrainingSamples", sample ->
    sample#"SymbolicallyVerified"));
assert(all(ToyCubicResult#"ValidationFibers", sample ->
    sample#"SymbolicallyVerified"));
ToyCubicY = ToyCubicResult#"ParameterRing";
ToyCubicCoefficients = ToyCubicResult#"fCoefficientFunctions";
assert(ToyCubicCoefficients#0 == -((gens ToyCubicY)#0)^2);
assert(ToyCubicCoefficients#1 == 0);
assert(ToyCubicCoefficients#2 == 1);
assert(ToyCubicResult#"Verified");
saveGeometricPolynomialBookkeeping(ToyCubicResult,
    "tmp/GeometricPolynomialToyCubic.txt");
saveGeometricPolynomialWorkingPoints(ToyCubicResult,
    "tmp/GeometricPolynomialToyCubicWorkingPoints.m2",
    "GeometricPolynomialToyCubicWorkingPoints");

print "end-to-end geometric-polynomial toy tests passed";

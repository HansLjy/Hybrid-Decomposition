-- From-scratch numerical test for the geometric polynomial F(y,T) of the
-- top-dimensional Steiner component.  This file intentionally does not load
-- the recorded SteinerGeometricSamples.m2 checkpoint.

path = prepend("src",path);
load "HybridDecomposition.m2";
load "assets/examples/steiner.m2";

SteinerFromScratchProjectionForms = {
    3*z3+3*z4+z5+5*z6,
    5*z2+3*z3-4*z4+z5-3*z6
    };
SteinerFromScratchPrimitiveElement =
    -12*z2+z3+z4-12*z5-11*z6;

-- N = binomial(d+D,d) = binomial(2+4,2) = 15 after D is discovered.
SteinerFromScratchTrainingPoints = {
    -- Nested total-degree Newton grid.  Prefixes of sizes 3, 6, 10, and 15
    -- are unisolvent for coefficient bounds 1, 2, 3, and 4 respectively.
    {2,-3},
    {3,-3}, {2,-2},
    {4,-3}, {3,-2}, {2,-1},
    {5,-3}, {4,-2}, {3,-1}, {2,0},
    {6,-3}, {5,-2}, {4,-1}, {3,0}, {2,1}
    };

SteinerFromScratchValidationPoints = {
    {7,2},
    {-2,5},
    {8,-4},
    {-3,-5}
    };

SteinerFromScratchResult = topDimensionalGeometricPolynomial(
    SteinerIdeal,
    SteinerDimension,
    DegreeSliceForms => SteinerFromScratchProjectionForms,
    DegreeSlicePoint => first SteinerFromScratchTrainingPoints,
    ProjectionForms => SteinerFromScratchProjectionForms,
    PrimitiveElement => SteinerFromScratchPrimitiveElement,
    TrainingSamplePoints => SteinerFromScratchTrainingPoints,
    IntegerSampleAttempts => 0,
    TrainingCheckpointPath =>
        "tmp/SteinerGeometricPolynomialFromScratch.partial.txt",
    ValidationSamplePoints => SteinerFromScratchValidationPoints,
    ValidationSamples => 4,
    ValidationTolerance => 10^(-18),
    EquationSeed => 271828,
    RelationScale => 10^60,
    PrintResults => true);

assert(SteinerFromScratchResult#"TopDimensionalDegree" == 4);
assert(SteinerFromScratchResult#"FiberDegree" == 4);
assert(SteinerFromScratchResult#"NumberOfTrainingSamples" == 15);
assert(SteinerFromScratchResult#"CoefficientDegreeBounds" == {4,3,2,1});
assert(#(SteinerFromScratchResult#"TrainingSamples") == 15);
assert(#(SteinerFromScratchResult#"ValidationFibers") == 4);
assert(all(SteinerFromScratchResult#"TrainingSamples", sample ->
    sample#"SymbolicallyVerified"));
assert(all(SteinerFromScratchResult#"ValidationFibers", sample ->
    sample#"SymbolicallyVerified"));
assert(SteinerFromScratchResult#"Verified");

SteinerFromScratchBookkeepingPath =
    "tmp/SteinerGeometricPolynomialFromScratch.txt";
saveGeometricPolynomialBookkeeping(
    SteinerFromScratchResult,
    SteinerFromScratchBookkeepingPath);

SteinerFromScratchWorkingPointsPath =
    "tmp/SteinerGeometricPolynomialWorkingPoints.m2";
saveGeometricPolynomialWorkingPoints(
    SteinerFromScratchResult,
    SteinerFromScratchWorkingPointsPath,
    "SteinerGeometricPolynomialWorkingPoints");

print "Steiner geometric-polynomial test passed";
print("bookkeeping written to " | SteinerFromScratchBookkeepingPath);
print("working points written to " |
    SteinerFromScratchWorkingPointsPath);

-- Input data for end-to-end tests of the week-4 geometric-polynomial
-- algorithm.  Test assertions and algorithm calls belong in test/, not here.

GeometricPolynomialToyCurveRing = QQ[x,y];
GeometricPolynomialToyCurve = new HashTable from {
    "Ring" => GeometricPolynomialToyCurveRing,
    "Ideal" => ideal(x^2-y),
    "Dimension" => 1,
    "DegreeSliceForms" => {y},
    "DegreeSlicePoint" => {1},
    "ProjectionForms" => {y},
    "PrimitiveElement" => x,
    -- The second proposed integer fiber is deliberately nonreduced.  It
    -- exercises rejection followed by rational sampling.
    "TrainingSamplePoints" => {{1},{0}},
    "ValidationSamplePoints" => {{2},{3}},
    "ExpectedDegree" => 2,
    "ExpectedFiberDegree" => 2,
    "ExpectedCoefficientDegreeBounds" => {2,1}
    };

GeometricPolynomialToySurfaceRing = QQ[u,v,w];
GeometricPolynomialToySurface = new HashTable from {
    "Ring" => GeometricPolynomialToySurfaceRing,
    "Ideal" => ideal(u^2-v-w),
    "Dimension" => 2,
    "DegreeSliceForms" => {v,w},
    "DegreeSlicePoint" => {1,2},
    "ProjectionForms" => {v,w},
    "PrimitiveElement" => u,
    -- Every coefficient-bound prefix is unisolvent: the first three points
    -- are noncollinear for degree <= 1, and all six fit degree <= 2.
    "TrainingSamplePoints" => {
        {1,2},{2,2},{1,3},{1,4},{2,3},{3,2}
        },
    "ValidationSamplePoints" => {{4,1},{-1,4}},
    "ExpectedDegree" => 2,
    "ExpectedFiberDegree" => 2,
    "ExpectedCoefficientDegreeBounds" => {2,1}
    };

GeometricPolynomialToyCubicRing = QQ[x1,x2,x3];
GeometricPolynomialToyCubic = new HashTable from {
    "Ring" => GeometricPolynomialToyCubicRing,
    "Ideal" => ideal(x1-x2*x3,x3^2-x2-1),
    "Dimension" => 1,
    -- Use an independent generic hyperplane for D.  The affine curve has
    -- degree three (the naive projective complete intersection has an
    -- extraneous component at infinity before saturation).
    "DegreeSliceForms" => {2*x1+3*x2+5*x3},
    "DegreeSlicePoint" => {7},
    "ProjectionForms" => {x1},
    "PrimitiveElement" => x2,
    "TrainingSamplePoints" => {{1},{2},{3},{4},{5}},
    "ValidationSamplePoints" => {{6},{7}},
    "ExpectedDegree" => 3,
    "ExpectedFiberDegree" => 3,
    "ExpectedCoefficientDegreeBounds" => {3,2,1}
    };

GeometricPolynomialToyExamples = new HashTable from {
    "Curve" => GeometricPolynomialToyCurve,
    "Surface" => GeometricPolynomialToySurface,
    "CubicCurve" => GeometricPolynomialToyCubic
    };

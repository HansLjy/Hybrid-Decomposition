-- Geometric polynomial f(T) for the top-dimensional Steiner component.
-- The coefficient functions are reconstructed from the first 15 independently
-- solved numerical fibers in SteinerGeometricSamples.m2.  Four additional
-- independent numerical fibers validated the result directly at their roots.

path = prepend("src",path);
load "src/HybridDecomposition.m2";
load "examples/steiner.m2";
load "examples/SteinerGeometricSamples.m2";

SteinerProjectionForms = {
    3*z3+3*z4+z5+5*z6,
    5*z2+3*z3-4*z4+z5-3*z6
    };
SteinerPrimitiveElement = -12*z2+z3+z4-12*z5-11*z6;
SteinerParameterRing = QQ[y_1,y_2];
SteinerGeometricPolynomialTrainingSamples =
    take(SteinerGeometricFiberSamples,15);

SteinerGeometricPolynomial = assembleGeometricPolynomial(
    SteinerDimension,
    4,
    SteinerProjectionForms,
    SteinerPrimitiveElement,
    SteinerParameterRing,
    SteinerGeometricPolynomialTrainingSamples,
    {4,3,2,1},
    0);

SteinerGeometricPolynomialValidation = new HashTable from {
    "ParameterPoints" => {
        {19/193,23/197},
        {37/223,41/227},
        {-71/263,73/269},
        {89/281,-97/283}
        },
    "MaximumRootResiduals" => {
        1.27369e-21,
        1.31254e-21,
        7.08001e-22,
        3.77321e-22
        },
    "Validated" => true,
    "ValidationMethod" => "independent numerical fibers; direct evaluation at primitive-element roots"
    };

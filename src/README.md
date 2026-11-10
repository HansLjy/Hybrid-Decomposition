# HybridDecomposition

The implementation is split into focused Macaulay2 packages. The compatibility
loader imports all public APIs:

```m2
path = prepend("src",path);
load "HybridDecomposition.m2";
```

`topDimensionalRUR` has been removed.

## Modules

| File | Public functions |
| --- | --- |
| `LLLKernel.m2` | `integerRelations` |
| `NumericalWitnessSet.m2` | `numericalWitnessSet`, `randomHyperplanes` |
| `DimensionDegree.m2` | `numericalDegree` |
| `WitnessSetRUR.m2` | `witnessSetRUR`, `verifyRUR` |
| `TopDimensionalGeometricPolynomial.m2` | `topDimensionalGeometricPolynomial` |

Each file is a package. Helper functions remain private to that package; only
the major functions and their option symbols are exported.

## Approximate integer kernels

`integerRelations M` LLL-reduces the columns of

```text
[ I ; round(S Re(M)) ; round(S Im(M)) ]
```

and retains primitive integer relations found at both `S` and `S/100`.
The returned hash includes the stable relations and their relative residuals.

## Numerical witness sets

`numericalWitnessSet(I,H)` intersects the variety defined by `I` with the
linear forms in `H`. It squares the system, solves in a rational
parameterization of the slice, filters candidates against the full system,
refines the accepted points, and returns both a `WitnessSet` and diagnostic
slice data.

```m2
R = QQ[x,y,z];
I = ideal(y-x^2,z-x^3);
H = ideal(x-1);
slice = numericalWitnessSet(I,H);
W = slice#"WitnessSet";
```

## Dimension and degree

For a known-dimensional slice, use `numericalDegree(I,H)`. Internally, the
module can also gauge both invariants by trying random slices from highest
possible dimension downward.

## RUR from a witness set

`witnessSetRUR` chooses a separating integer linear form automatically. When
the primitive element must be fixed, pass its coefficients explicitly:

```m2
rur = witnessSetRUR(
    W,
    ring I,
    LinearFormCoefficients => {1,2,3});
```

`verifyRUR(I,rur)` verifies the original equations exactly.
`verifyRUR(I,H,rur)` verifies both the system and the slicing hyperplanes.

## Top-dimensional geometric polynomial

`topDimensionalGeometricPolynomial(I,d)` computes the top-dimensional degree,
constructs and exactly verifies numerical fiber RURs using a common primitive
element, interpolates the bounded coefficient polynomials, and validates the
result on independent fibers.

## Tests

Each test function has its own file under `../test`.
`../test/Tests.m2` is the common loader.
All input systems, benchmark data, and runnable example scripts are under
`../examples`.

From the repository root:

```sh
M2 --script test/Tests.m2
M2 -q --stop -e 'load "test/Tests.m2"; testSteinerDegree();'
M2 -q --stop -e 'load "test/Tests.m2"; testSteinerRecordedRUR();'
M2 -q --stop -e 'load "test/Tests.m2"; testSteinerGeometricPolynomialFromScratch();'
```

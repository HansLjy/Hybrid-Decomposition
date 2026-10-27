# HybridDecomposition

`HybridDecomposition.m2` computes rational univariate representations (RURs)
for the irreducible components of the **top-dimensional part** of a polynomial
system over `QQ`. The former all-dimensional hybrid-decomposition entry point
has been removed.

## Unified interface

The main entry point takes an ideal and its dimension:

```m2
load "HybridDecomposition.m2";
R = QQ[x,y,z];
I = ideal(y-x^2, z-x^3);
result = topDimensionalRUR(I, 1);

result#"Hyperplanes"
result#"WitnessPoints"
result#"ComponentRURs"
result#"Verified"
result#"Timings"
```

For each irreducible component, `result#"ComponentRURs"` contains a
separating linear form, an integer polynomial `f`, and coordinate data
`(g_i,d_i)` representing

```text
X_i = g_i(T)/(d_i f'(T)).
```

When `PrintResults => true`, the projected roots of `f` and their
multiplicities are printed component by component. They are also retained as
`component#"RootsWithMultiplicities"`, whose entries are `(root,multiplicity)`
pairs.

Every phase is timed in CPU seconds. The top-level `result#"Timings"` hash includes setup, the numerical solve, candidate filtering and initial refinement, witness refinement, numerical decomposition, total RUR reconstruction, exact symbolic verification, per-component timings, and the total method time. Each entry of `result#"ComponentRURs"` also has a `"Timings"` hash separating point refinement, witness-set construction, RUR reconstruction, symbolic verification, and its component total.

The top-level result also records the exact rational slicing hyperplanes, the
square subsystem used for the numerical solve, the accepted witness points,
their residuals, and the numerical component grouping. Supplying
`NumericalDataPath => "..."` checkpoints the numerical slice before
decomposition and reconstruction. `saveTopDimensionalRURData(result,path)`
saves the complete numerical data and exact RURs after reconstruction.

The default path numerically decomposes the witness set. For a reproducible
replay of previously saved numerical work, pass `Hyperplanes`, `SlicePoints`,
and `ComponentPointGroups`; this avoids regenerating those results.

## Exact symbolic verification

`verifyRUR(system,componentRUR)` is independent of the numerical residual
checks. It creates a univariate rational-function field, substitutes

```text
X_i = g_i/(d_i f')
```

into every input polynomial, clears denominators by taking the numerator, and
computes its remainder modulo `f`. The returned `"Verified"` value is true
exactly when all remainders are zero. The substituted rational functions,
cleared numerators, and individual remainders are retained in the result.

`topDimensionalRUR` runs this verification both on the original system and on
the system augmented by the slicing hyperplanes. A component is marked
`"SymbolicallyVerified"` only if both checks pass.

## Steiner example

The source is `../assets/examples/steiner.m2`. Its exported names are
`SteinerRing`, `SteinerIdeal`, and `SteinerDimension`; the recorded dimension
is

```text
SteinerDimension = 2.
```

The saved computation is in `../assets/examples/steiner-results.m2`. It
contains all numerical witness coordinates and residuals, the exact square
subsystem, the component grouping, and the reconstructed RUR. The exact
rational hyperplanes are

```text
3*z3 + 3*z4 + z5 + 5*z6
5*z2 + 3*z3 - 4*z4 + z5 - 3*z6 + 5
```

The reduced top-dimensional slice has one recorded irreducible component of
degree 4. Its separating form and polynomial are

```text
t = -12*z2 + z3 + z4 - 12*z5 - 11*z6

f = 5184*T^4 + 1053632*T^3 + 33818504*T^2
    - 2076341680*T + 22158224085.
```

Run the saved-result regression without regenerating numerical data:

```m2
load "HybridDecomposition.m2";
testSteinerRecordedRUR();
```

It checks dimension 2, two slicing hyperplanes, four witness points, one
degree-4 component, the recorded residual threshold, and exact divisibility
of every substituted Steiner equation by `f`.

An independent exact computation is available in
`../assets/examples/steiner-symbolic.m2`. It uses the `Msolve` package to
compute the dimension from a characteristic-zero Gröbner basis, form the same
rational slice, project it to a separating line, compute a symbolic RUR, and
verify all five equations and both hyperplanes exactly. From the repository
root, run:

```sh
M2 --script assets/examples/steiner-symbolic.m2
```

`testSteiner()` performs the complete numerical and symbolic computation from
scratch and does not load `steiner-results.m2`. It recomputes the dimension,
exact slice RUR, 188 square-subsystem candidates, four accepted witness
points, numerical RUR reconstruction, point-set comparisons, and exact
verification. Run it from `src` with:

```m2
load "HybridDecomposition.m2";
S = testSteiner();
S#"Timings"
S#"TestTimings"
S#"ElapsedTimings"
```

`S#"Timings"` contains the CPU-time phases of `topDimensionalRUR`. `S#"TestTimings"` additionally records CPU times for the dimension computation, the independent exact slice RUR, the complete method timing hash, and the entire test. `S#"ElapsedTimings"` contains wall-clock times for the `msolve` dimension computation, the exact sliced `msolveRUR`, their sum, and the complete numerical `topDimensionalRUR` call. It also reports the numerical-method elapsed time divided by the sliced `msolveRUR` time and by the combined `msolve` dimension-plus-RUR time. The latest recorded run is also stored in `../assets/examples/steiner-results.m2`.

## LLL reconstruction

Each polynomial is recovered from one approximate integer-kernel problem,
not by reconstructing coefficients independently. For
`f=c_0+...+c_N T^N`, a projected witness value `beta_j` of multiplicity `m_j`
contributes

```text
sum_r c_r (d^k/dT^k T^r)(beta_j) = 0,  0 <= k < m_j.
```

For a numerical matrix `M`, the implementation LLL-reduces the columns of

```text
[ I ; round(S Re(M)) ; round(S Im(M)) ].
```

It accepts a primitive relation only when it is found at both `S` and
`S/100`. Coordinate numerators and their denominators are recovered together
from analogous shared relation matrices.

## Other tests

`testToyExamples()` checks the directly constructed examples in
`ToyExamples.m2`. `testSys2449EquidimensionalComponents()` exercises the
top-dimensional interface on the dimension-8, degree-4 `Sys2449` example and
checks its degree-1 and degree-3 components. `testExamples()` runs the toy,
Sys2449, fresh Steiner, and saved-result Steiner tests.

Run Macaulay2 from this directory because the script loads its support files
by relative name:

```sh
cd src
M2 -q --stop -e 'load "HybridDecomposition.m2"; testSteiner();'
```

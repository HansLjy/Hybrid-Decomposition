# HybridDecomposition handoff

## Current scope

The repository now handles only top-dimensional components. The old
all-dimensional `hybridDecomposition` path was removed. The public workflow is

```m2
result = topDimensionalRUR(I, dimension);
componentRURs = result#"ComponentRURs";
```

`I` must be an ideal over `QQ`. The result keeps the exact rational slice,
square subsystem, numerical points and residuals, irreducible point groups,
component RURs, and exact-verification records.

## Computation

`topDimensionalRUR` generates (or accepts) exactly `dimension` rational
hyperplanes, parameterizes their intersection, solves a square subsystem,
filters candidates against every original equation, and refines the retained
top-dimensional witness points. The witness set is split into irreducible
components, and `componentRepresentation` reconstructs one RUR per group by
stable LLL relations at two scales.

Recorded numerical work can be replayed by passing `Hyperplanes`,
`SlicePoints`, and `ComponentPointGroups`. This is the path used for the saved
Steiner result and requires no regeneration.

## Verification

`verifyRUR(system,result)` substitutes
`X_i=g_i/(d_i f')` exactly, takes the numerator of each resulting univariate
rational function, and checks that its remainder modulo `f` is zero.
`topDimensionalRUR` applies it to both the original system and the sliced
system.

## Steiner fixture

- `assets/examples/steiner.m2` exports `SteinerRing`, `SteinerIdeal`, and
  `SteinerDimension = 2`.
- `assets/examples/steiner-results.m2` stores the rational hyperplanes, square
  subsystem, four 300-bit witness points, normalized residuals, one component
  group, and the exact degree-4 RUR.
- The recorded hyperplanes are
  `3*z3+3*z4+z5+5*z6` and
  `5*z2+3*z3-4*z4+z5-3*z6+5`.
- `testSteinerRecordedRUR()` reloads this data and verifies all original
  equations symbolically without recomputing the numerical slice.
- `testSteiner()` loads no saved results: it recomputes the exact dimension
  and symbolic slice RUR, solves and filters the numerical square subsystem,
  reconstructs the numerical RUR, compares both solution sets, and performs
  exact verification.

## Tests

Run from `src`:

```m2
load "HybridDecomposition.m2";
testSteiner();
testSteinerRecordedRUR();
testToyExamples();
testSys2449EquidimensionalComponents();
```

`testExamples()` runs the toy, Sys2449, fresh Steiner, and recorded Steiner
groups. The Sys2449 benchmark uses the unified top-dimensional interface and
expects component degrees 1 and 3.

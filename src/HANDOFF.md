# HybridDecomposition handoff

The former monolithic implementation and `topDimensionalRUR` entry point have
been removed. Load `HybridDecomposition.m2` to import the five focused
packages:

1. `LLLKernel.m2`: stable approximate integer relations via LLL.
2. `NumericalWitnessSet.m2`: numerical intersection with supplied linear
   hyperplanes.
3. `DimensionDegree.m2`: numerical degree for a supplied slice and numerical
   dimension/degree gauging with random slices.
4. `WitnessSetRUR.m2`: separating-linear-form selection, RUR reconstruction
   from a witness set, and exact verification.
5. `TopDimensionalGeometricPolynomial.m2`: the end-to-end geometric
   polynomial algorithm.

The common test loader is `../test/Tests.m2`. The retained regressions are the
recorded Steiner RUR verification and the from-scratch Steiner geometric
polynomial computation.

Example systems, saved benchmark data, and standalone example scripts are
collected in the root-level `../examples` directory.

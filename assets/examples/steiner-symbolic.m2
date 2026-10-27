-- Exact symbolic computation for the Steiner example.
-- Run with:
--   M2 --script assets/examples/steiner-symbolic.m2

SteinerSymbolicDirectory = currentFileDirectory;
needsPackage "Msolve";
load(SteinerSymbolicDirectory | "steiner.m2");

SteinerSymbolicThreads = 4;

-- Compute the dimension from an exact characteristic-zero Groebner basis.
-- Taking the dimension of its lead monomial ideal is inexpensive once the
-- Groebner basis has been computed.
SteinerLeadMonomials = time msolveLeadMonomials(
    SteinerIdeal,Threads => SteinerSymbolicThreads,Verbosity => 0);
SteinerLeadMonomialIdeal = ideal SteinerLeadMonomials;
SteinerComputedDimension = dim SteinerLeadMonomialIdeal;
assert(SteinerComputedDimension == SteinerDimension);

-- Intersect with the same exact rational hyperplanes used by the numerical
-- computation and confirm that the slice is zero-dimensional.
SteinerSymbolicHyperplanes = ideal(
    3*z3+3*z4+z5+5*z6,
    5*z2+3*z3-4*z4+z5-3*z6+5);
SteinerSymbolicSliceIdeal = SteinerIdeal + SteinerSymbolicHyperplanes;
SteinerSliceLeadMonomials = time msolveLeadMonomials(
    SteinerSymbolicSliceIdeal,
    Threads => SteinerSymbolicThreads,Verbosity => 0);
SteinerSliceDimension = dim ideal SteinerSliceLeadMonomials;
assert(SteinerSliceDimension == 0);

-- msolve chooses an exact separating linear form and projects the distinct
-- slice points to a univariate polynomial.  The original slice is nonreduced:
-- its scheme degree is 20, while the squarefree projection polynomial has
-- degree 4 and represents its four distinct points.
SteinerMsolveRUR = time msolveRUR(
    SteinerSymbolicSliceIdeal,
    Threads => SteinerSymbolicThreads,Verbosity => 0);
SteinerSliceSchemeDegree = SteinerMsolveRUR#"degree";
-- In the Msolve output convention the univariate parameter is the negative
-- of the displayed source-ring form, so store the form that maps to T.
SteinerMsolveLinearForm = SteinerMsolveRUR#"T";
SteinerProjectionLinearForm = -SteinerMsolveLinearForm;
SteinerProjectionPolynomial = SteinerMsolveRUR#"findRootsUniPoly";
SteinerProjectionDerivative = SteinerMsolveRUR#"denominator";
SteinerRURRing = ring SteinerProjectionPolynomial;
SteinerRURVariable = (gens SteinerRURRing)#0;

-- msolve uses X_i=-v_i(T)/f'(T).  Its list has one final bookkeeping entry
-- for the separating form, so only the first five entries are coordinates.
SteinerCoordinateNumerators = take(
    -SteinerMsolveRUR#"numerator",numgens SteinerRing);
assert(SteinerProjectionDerivative == diff(
    SteinerRURVariable,SteinerProjectionPolynomial));
assert(gcd(SteinerProjectionPolynomial,SteinerProjectionDerivative) == 1);
assert(first degree SteinerProjectionPolynomial == 4);

SteinerSymbolicRUR = new HashTable from {
    "LinearForm" => SteinerProjectionLinearForm,
    "f" => SteinerProjectionPolynomial,
    "fPrime" => SteinerProjectionDerivative,
    "Numerators" => SteinerCoordinateNumerators,
    "Denominators" => apply(numgens SteinerRing, i -> 1)
    };

-- Exact verification: substitute X_i=g_i/f' into the five original
-- equations and the two hyperplanes, clear denominators, and reduce modulo f.
SteinerRURFractionField = frac SteinerRURRing;
SteinerCoordinateFunctions = apply(SteinerCoordinateNumerators, g ->
    sub(g,SteinerRURFractionField) /
        sub(SteinerProjectionDerivative,SteinerRURFractionField));
SteinerRURSubstitution = map(
    SteinerRURFractionField,SteinerRing,SteinerCoordinateFunctions);
SteinerSymbolicRemainders = apply(
    SteinerSymbolicSliceIdeal_*, p ->
        numerator(SteinerRURSubstitution p) % SteinerProjectionPolynomial);
SteinerProjectionRemainder = numerator(
    SteinerRURSubstitution SteinerProjectionLinearForm -
        sub(SteinerRURVariable,SteinerRURFractionField)) %
            SteinerProjectionPolynomial;
SteinerSymbolicallyVerified = (
    all(SteinerSymbolicRemainders, remainder -> remainder == 0)
    and SteinerProjectionRemainder == 0);
assert SteinerSymbolicallyVerified;

print("Steiner dimension = " | toString SteinerComputedDimension);
print("slice dimension = " | toString SteinerSliceDimension |
    ", scheme degree = " | toString SteinerSliceSchemeDegree |
    ", distinct points = " |
        toString first degree SteinerProjectionPolynomial);
print("projection linear form = " | toString SteinerProjectionLinearForm);
print("f = " | toString SteinerProjectionPolynomial);
print("f' = " | toString SteinerProjectionDerivative);
scan(#SteinerCoordinateNumerators, i ->
    print("g_" | toString(i+1) | " = " |
        toString SteinerCoordinateNumerators#i));
print("remainders = " | toString SteinerSymbolicRemainders);
print("projection remainder = " | toString SteinerProjectionRemainder);
print("symbolically verified = " | toString SteinerSymbolicallyVerified);

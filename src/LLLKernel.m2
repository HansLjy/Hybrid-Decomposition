newPackage(
    "LLLKernel",
    Version => "1.0",
    Headline => "approximate integer kernels via LLL",
    PackageImports => {"LLLBases"}
    )

export {
    "integerRelations",
    "RelationScale",
    "RelationTolerance",
    "RelationMaxHeight"
    }

primitiveVector = c -> (
    nonzero := select(c, x -> x != 0);
    if #nonzero == 0 then return null;
    g := fold(nonzero / (x -> abs x), gcd);
    result := apply(c, x -> x // g);
    firstNonzero := first select(result, x -> x != 0);
    if firstNonzero < 0 then -result else result
    );

relativeRelationResidual = (M,c) -> max apply(numrows M, i -> (
    value := sum(numcols M, j -> M_(i,j) * c#j);
    scale := 1 + sum(numcols M, j -> abs(M_(i,j)) * abs(c#j));
    abs(value) / scale
    ));

relationsAtScale = (M,scale,tolerance,maxHeight) -> (
    m := numcols M;
    realRows := apply(numrows M, i ->
        apply(m, j -> round(scale * realPart M_(i,j))));
    imaginaryRows := apply(numrows M, i ->
        apply(m, j -> round(scale * imaginaryPart M_(i,j))));
    lattice := matrix(ZZ, entries id_(ZZ^m) | realRows | imaginaryRows);
    reduced := LLL lattice;
    candidates := {};
    for j from 0 to numcols reduced - 1 do (
        c := primitiveVector apply(m, i -> reduced_(i,j));
        if c =!= null
        and max(c / abs) <= maxHeight
        and relativeRelationResidual(M,c) <= tolerance
        then candidates = append(candidates,c);
        );
    unique candidates
    );

integerRelations = method(Options => {
    RelationScale => 10^60,
    RelationTolerance => 10^(-12),
    RelationMaxHeight => 10^30
    });

integerRelations Matrix := o -> M -> (
    if numrows M == 0 or numcols M == 0 then
        error "integerRelations expects a nonempty matrix";
    scale := o.RelationScale;
    if class scale =!= ZZ or scale <= 0 then
        error "RelationScale must be a positive integer";
    firstRelations := relationsAtScale(
        M,scale,o.RelationTolerance,o.RelationMaxHeight);
    secondScale := max(1000, floor(scale/100));
    secondRelations := relationsAtScale(
        M,secondScale,o.RelationTolerance,o.RelationMaxHeight);
    stable := select(firstRelations, c -> member(c,secondRelations));
    new HashTable from {
        "Relations" => stable,
        "Residuals" => apply(stable, c -> relativeRelationResidual(M,c)),
        "FirstScaleRelations" => firstRelations,
        "SecondScaleRelations" => secondRelations,
        "Scale" => scale,
        "SecondScale" => secondScale
        }
    );

end;

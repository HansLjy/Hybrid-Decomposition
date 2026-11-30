newPackage(
    "HypersurfaceReconstruction",
    Version => "1.0",
    Headline => "LLL reconstruction from random line intersections",
    PackageImports => {"LLLKernel"}
    )

export {
    "reconstructHypersurface",
    "LineCoefficientBound",
    "MaxLineAttempts"
    }

lineIntersectionSample = (f,S,offset,direction,workingPrecision) -> (
    n := #offset;
    t := S_0;
    parameterize := map(S,ring f,apply(n, j -> offset#j+direction#j*t));
    restriction := parameterize f;
    if restriction == 0 or first degree restriction == 0 then return null;

    -- Handle a zero root separately because roots can fail on it at high precision.
    zeroMultiplicity := min flatten exponents restriction;
    nonzeroPart := restriction // t^zeroMultiplicity;
    parameters := if first degree nonzeroPart == 0 then {}
        else roots(nonzeroPart,Precision => workingPrecision);
    if zeroMultiplicity > 0 then parameters = {toCC(workingPrecision,0)} | parameters;
    if #parameters == 0 then return null;
    parameter := parameters#(random(#parameters));
    apply(n, j -> offset#j+direction#j*parameter)
    );

reconstructHypersurface = method(Options => {
    LineCoefficientBound => 100,
    MaxLineAttempts => 50,
    Precision => 300,
    RelationScale => 10^60,
    RelationTolerance => 10^(-30),
    RelationMaxHeight => 10^20
    });

reconstructHypersurface RingElement := o -> f -> (
    R := ring f;
    if class R =!= PolynomialRing or not member(coefficientRing R,{ZZ,QQ}) then
        error "reconstructHypersurface expects a polynomial over ZZ or QQ";
    if f == 0 or (coefficientRing R === QQ and
        any(terms f, term -> denominator leadCoefficient term != 1)) then
        error "reconstructHypersurface expects a nonzero polynomial with integer coefficients";
    d := max apply(exponents f, sum);
    if d <= 0 then error "reconstructHypersurface expects a nonconstant polynomial";
    if not all({o.LineCoefficientBound,o.MaxLineAttempts,o.Precision}, k ->
        class k === ZZ and k > 0) then
        error "LineCoefficientBound, MaxLineAttempts, and Precision must be positive integers";

    -- Use total degree even if R has a nonstandard grading.
    n := numgens R;
    standardRing := ZZ(monoid[
        Variables => n, VariableBaseName => "monomialVariable"]);
    transfer := map(R,standardRing,gens R);
    mons := flatten entries basis(0,d,standardRing);
    mons = mons / transfer;
    S := QQ(monoid[{getSymbol "lineParameter"}]);
    K := CC_(o.Precision);
    evaluation := map(K^0,K^(#mons),0);
    samples := {};
    triedLines := {};
    previous := null;
    recovered := null;
    attempts := 0;
    bound := o.LineCoefficientBound;

    while recovered === null and attempts < o.MaxLineAttempts do (
        attempts = attempts+1;
        offset := apply(n, j -> random(-bound,bound));
        direction := apply(n, j -> random(-bound,bound));
        if all(direction, b -> b == 0) then continue;
        triedLines = append(triedLines,(offset,direction));
        sample := lineIntersectionSample(f,S,offset,direction,o.Precision);
        if sample === null then continue;

        samples = append(samples,sample);
        evaluate := map(K,R,sample);
        evaluation = evaluation || matrix(K,{mons / evaluate});
        relations := (integerRelations(evaluation,
            RelationScale => o.RelationScale,
            RelationTolerance => o.RelationTolerance,
            RelationMaxHeight => o.RelationMaxHeight))#"Relations";
        -- Compare squared Euclidean norms and break ties lexicographically.
        ranked := sort apply(relations, c -> {sum(c, a -> a^2),c});
        current := if #ranked == 0 then null else last first ranked;
        if current =!= null and current === previous then recovered = current;
        previous = current;
        );

    -- A null polynomial means no candidate stabilized within the line budget.
    new HashTable from {
        "Polynomial" => (if recovered === null then null else
            sum(#mons, j -> recovered#j*mons#j)),
        "Coefficients" => recovered,
        "Monomials" => mons,
        "EvaluationMatrix" => evaluation,
        "Samples" => samples,
        "Lines" => triedLines, -- Pairs (offset,direction) for offset + t*direction.
        "LineAttempts" => attempts
        }
    );

end;

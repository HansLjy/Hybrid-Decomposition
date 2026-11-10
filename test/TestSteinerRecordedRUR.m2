
testSteinerRecordedRUR = () -> (
    load "examples/steiner.m2";
    load "examples/steiner-results.m2";

    assert(SteinerDimension == 2);
    assert(SavedTopDimensionalDimension == SteinerDimension);
    assert(numgens SavedTopDimensionalHyperplanes == SteinerDimension);
    assert(#SavedTopDimensionalWitnessPointCoordinates == 4);
    assert(#SavedTopDimensionalComponentPointCoordinates == 1);
    assert(#first SavedTopDimensionalComponentPointCoordinates == 4);
    assert(all(flatten SavedTopDimensionalNormalizedResiduals,
        residual -> residual < 10^(-45)));
    assert(SavedTopDimensionalVerified);

    savedComponent := first SavedTopDimensionalRURs;
    assert(savedComponent#"Degree" == 4);
    coordinateData := apply(#(savedComponent#"NumeratorPolynomials"), i ->
        new HashTable from {
            "Numerator" => (savedComponent#"NumeratorPolynomials")#i,
            "Denominator" => (savedComponent#"Denominators")#i,
            "Reconstructed" => true
            });
    component := new HashTable from {
        "Reconstructed" => true,
        "f" => savedComponent#"f",
        "SquareFreePart" => savedComponent#"SquareFreePart",
        "CoordinateRepresentations" => coordinateData
        };
    verification := verifyRUR(SteinerIdeal,component);
    combinedVerification := verifyRUR(
        SteinerIdeal,SavedTopDimensionalHyperplanes,component);
    sliceVerification := combinedVerification#"SliceVerification";
    assert(verification#"Verified");
    assert(sliceVerification#"Verified");
    assert(all(verification#"Remainders", remainder -> remainder == 0));
    assert(all(sliceVerification#"Remainders", remainder -> remainder == 0));
    print "recorded Steiner RUR verification completed";
    new HashTable from {
        "Dimension" => SteinerDimension,
        "Hyperplanes" => SavedTopDimensionalHyperplanes,
        "WitnessPointCoordinates" => SavedTopDimensionalWitnessPointCoordinates,
        "ComponentRUR" => savedComponent,
        "Verification" => verification,
        "CombinedVerification" => combinedVerification,
        "SliceVerification" => sliceVerification
        }
    );

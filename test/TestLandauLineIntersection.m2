testAcnodeLineIntersection = () -> (
    load "examples/LandauDiscriminants.m2";
    g := aa1*aa2*aa3*aa4*aa5*LandauAcnodeFullU;
    L := ideal(-4*sa-8*ta+3*Ma-5*ma,5*sa+4*ta+7*Ma+4*ma);

    pts := landauLineIntersection(LandauAcnodeFullF,g,
        {aa5,aa1,aa2,aa3,aa4},{ta,sa,Ma,ma},L);
    print(#pts);
    print(pts);
    pts
    );

testLandauDiscriminantReconstruction = () -> (
    R := QQ[x0,x1,p0,p1,p2];
    (xVar0,xVar1,pVar0,pVar1,pVar2) := toSequence gens R;
    F := pVar0*xVar1^2+2*pVar1*xVar0*xVar1+pVar2*xVar0^2;
    expected := pVar1^2-pVar0*pVar2;
    unknowns := {xVar0,xVar1};
    parameters := {pVar0,pVar1,pVar2};

    firstSlice := reconstructLandauDiscriminant(F,1_R,unknowns,parameters,2,
        LandauMaxLineAttempts => 1);
    assert(firstSlice#"Polynomial" === null);
    assert(numrows firstSlice#"EvaluationMatrix" == 2);

    result := reconstructLandauDiscriminant(F,1_R,unknowns,parameters,2,
        LandauMaxLineAttempts => 2);
    recovered := result#"Polynomial";
    assert(recovered === expected or recovered === -expected);
    A := result#"EvaluationMatrix";
    assert(numrows A == 4 and numcols A == 6);
    assert(#(result#"Samples") == numrows A and #(result#"Lines") == 2);
    result
    );

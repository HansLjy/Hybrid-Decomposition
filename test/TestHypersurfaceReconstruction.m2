testNodalCubicReconstruction = () -> (
    R := QQ[x,y];
    f := R_1^2-R_0^2*(R_0+1);
    setRandomSeed 29;
    result := reconstructHypersurface f;

    recovered := result#"Polynomial";
    assert(recovered === f or recovered === -f);
    evaluation := result#"EvaluationMatrix";
    assert(numcols evaluation == 10);
    assert(numrows evaluation == #(result#"Samples"));
    assert(numrows evaluation >= 2);

    result
    );

testQuinticReconstruction = () -> (
    R := QQ[x,y,z,w];
    (xVar,yVar,zVar,wVar) := toSequence gens R;
    f := wVar^2-(xVar^5+2*xVar^2*yVar*zVar-3*xVar*yVar^2+yVar*zVar^2+zVar^2+yVar+1);
    setRandomSeed 29;
    result := reconstructHypersurface f;

    recovered := result#"Polynomial";
    assert(recovered === f or recovered === -f);
    evaluation := result#"EvaluationMatrix";
    assert(numcols evaluation == 126);
    assert(numrows evaluation == #(result#"Samples"));
    assert(numrows evaluation >= 2);

    result
    );

testLargeCoefficientCubicReconstruction = () -> (
    R := QQ[x,y,z,w];
    (xVar,yVar,zVar,wVar) := toSequence gens R;
    f := 100003*wVar^2-(900001*xVar^3+730019*xVar*yVar*zVar-520021*xVar*yVar
        +410029*yVar*zVar+310049*zVar^2+230003*yVar+110017);
    setRandomSeed 29;
    result := reconstructHypersurface f;

    recovered := result#"Polynomial";
    assert(recovered === f or recovered === -f);
    evaluation := result#"EvaluationMatrix";
    assert(numcols evaluation == 35);
    assert(numrows evaluation == #(result#"Samples"));
    assert(numrows evaluation >= 2);

    result
    );

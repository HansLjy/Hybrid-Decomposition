-- Mizera--Telen, Landau Discriminants, Examples 10 and 12.
-- The polynomials use equal squared masses M (external) and m (internal).
-- Keep m as a parameter; work in the Schwinger-parameter chart alpha_E=1.
-- Differentiate the homogeneous F before setting alpha_E=1, then impose
-- g=(product alpha_e)*U != 0 when sampling the incidence variety.
-- Load from the repository root: load "examples/LandauDiscriminants.m2";

-- Acnode: Example 10, alpha_5=1.
LandauAcnodeRing = QQ[s,t,M,m,a1,a2,a3,a4];
LandauAcnodeU = (a1+a2+a3+a4)+(a4+a1)*(a2+a3);
LandauAcnodeF = (s*a1*a3+t*a2*a4
    +M*(a1*a2+a2*a3*(a1+a4+1)+a3*a4
        +a1*a4*(a2+a3+1))
    -m*(a1+a2+a3+a4+1)*LandauAcnodeU);
LandauAcnodeG = a1*a2*a3*a4*LandauAcnodeU;

-- Envelope: Fig. 1e and Eq. (5), alpha_6=1.  Its graph is K_4, with
-- edges alpha_1,...,alpha_4 on the cycle and alpha_5,alpha_6 diagonals.
LandauEnvelopeRing = QQ[S,T,B,mu,b1,b2,b3,b4,b5,z];
LandauEnvelopeU = ((
    b1*b2*b3+b1*b2*b4+b1*b2*b5+b1*b3*b4+b1*b3*b5
    +b1*b4*b5+b2*b3*b4+b2*b3*b5+b2*b4*b5+b3*b4*b5)
    +(b1*b2+b1*b3+b1*b4+b1*b5+b2*b3+b2*b4+b2*b5
        +b3*b4+b3*b5+b4*b5));
-- The displayed expression is e_3(b1,...,b5,1) with four star
-- monomials removed (b1*b2*b5, b2*b3, b3*b4*b5, b1*b4).
LandauEnvelopeU = (LandauEnvelopeU
    -b1*b2*b5-b2*b3-b3*b4*b5-b1*b4);
LandauEnvelopeF = (
    S*b1*b3*(b5-b2*b4)+T*b2*b4*(b5-b1*b3)
    +B*(b1*b2*b5*(b3+b4+1)
        +b2*b3*(b1+b4+b5)
        +b3*b4*b5*(b1+b2+1)
        +b1*b4*(b2+b3+b5)
        +4*b1*b2*b3*b4)
    -mu*(b1+b2+b3+b4+b5+1)*LandauEnvelopeU);
LandauEnvelopeG = b1*b2*b3*b4*b5*LandauEnvelopeU;

-- Use a separate polynomial ring to differentiate before setting alpha_E=1.
LandauAcnodeFull = QQ[sa,ta,Ma,ma,aa1,aa2,aa3,aa4,aa5];
LandauAcnodeFullU = aa5*(aa1+aa2+aa3+aa4)+(aa4+aa1)*(aa2+aa3);
LandauAcnodeFullF = (sa*aa1*aa3*aa5+ta*aa2*aa4*aa5
    +Ma*(aa1*aa2*aa5+aa2*aa3*(aa1+aa4+aa5)+aa3*aa4*aa5
        +aa1*aa4*(aa2+aa3+aa5))
    -ma*(aa1+aa2+aa3+aa4+aa5)*LandauAcnodeFullU);
LandauAcnodeMap = map(LandauAcnodeRing,LandauAcnodeFull,
    {s,t,M,m,a1,a2,a3,a4,1});
LandauAcnodeIdeal = ideal(
    apply({aa1,aa2,aa3,aa4,aa5},
        a -> LandauAcnodeMap(diff(a,LandauAcnodeFullF))));

LandauEnvelopeFull = QQ[se,te,Me,me,bb1,bb2,bb3,bb4,bb5,bb6];
LandauEnvelopeEdges = {bb1,bb2,bb3,bb4,bb5,bb6};
LandauEnvelopeFullU = (sum(subsets(LandauEnvelopeEdges,3),
    triple -> product triple)
    -bb1*bb2*bb5-bb2*bb3*bb6-bb3*bb4*bb5-bb1*bb4*bb6);
LandauEnvelopeFullF = (
    se*bb1*bb3*(bb5*bb6-bb2*bb4)
    +te*bb2*bb4*(bb5*bb6-bb1*bb3)
    +Me*(bb1*bb2*bb5*(bb3+bb4+bb6)
        +bb2*bb3*bb6*(bb1+bb4+bb5)
        +bb3*bb4*bb5*(bb1+bb2+bb6)
        +bb1*bb4*bb6*(bb2+bb3+bb5)
        +4*bb1*bb2*bb3*bb4)
    -me*(bb1+bb2+bb3+bb4+bb5+bb6)*LandauEnvelopeFullU);
LandauEnvelopeMap = map(LandauEnvelopeRing,LandauEnvelopeFull,
    {S,T,B,mu,b1,b2,b3,b4,b5,1});
LandauEnvelopeIdeal = ideal(
    apply(LandauEnvelopeEdges,
        a -> LandauEnvelopeMap(diff(a,LandauEnvelopeFullF)))
    | {1-z*LandauEnvelopeG});

-- Example 10's known factors, for an independent check AFTER sampling.
-- They are not supplied to the numerical solver or LLL routine.
LandauAcnodeP = s+t;
LandauAcnodeQ = s*t;
LandauAcnodeDelta1 = (
    9*m^4*LandauAcnodeP^4
    +9*M*m^3*(M-6*m)*LandauAcnodeP^3
    +9*M^2*m^2*(M-3*m)^2*LandauAcnodeP^2
    +LandauAcnodeQ*(-10*m^3*LandauAcnodeP^3
        +9*M^2*m^2*LandauAcnodeP^2
        +6*M^2*m*(2*M-15*m)*(M-3*m)*LandauAcnodeP
        +16*M^3*(M-3*m)^3)
    +LandauAcnodeQ^2*(m^2*LandauAcnodeP^2
        +M*m*(42*m-11*M)*LandauAcnodeP
        -M^2*(8*M^2-84*M*m+207*m^2))
    +M*(M-4*m)*LandauAcnodeQ^3);
LandauAcnodeDelta2 = (m^2*(4*M^2-5*M*LandauAcnodeP
    +LandauAcnodeP^2)-m*LandauAcnodeQ*(LandauAcnodeP-5*M)
    -M^2*LandauAcnodeQ);


-- Example 12, Eq. (23): one degree-8 envelope component.  The paper
-- obtains the other two by relabelling s and t, and then t with u=4M-s-t.
LandauEnvelopeDelta1 = (
    -16*S*B^7
    -432*mu^2*B^6
    +20*S^2*B^6
    +192*mu*S*B^6
    +4*S*T*B^6
    +1728*mu^3*B^5
    -8*S^3*B^5
    -240*mu*S^2*B^5
    -48*mu^2*S*B^5
    +216*mu^2*T*B^5
    -8*S^2*T*B^5
    -72*mu*S*T*B^5
    -2592*mu^4*B^4
    +S^4*B^4
    +96*mu*S^3*B^4
    +492*mu^2*S^2*B^4
    -27*mu^2*T^2*B^4
    +S^2*T^2*B^4
    +6*mu*S*T^2*B^4
    -1280*mu^3*S*B^4
    -864*mu^3*T*B^4
    +2*S^3*T*B^4
    +134*mu*S^2*T*B^4
    -84*mu^2*S*T*B^4
    +1728*mu^5*B^3
    -12*mu*S^4*B^3
    -240*mu^2*S^3*B^3
    -128*mu^3*S^2*B^3
    +108*mu^3*T^2*B^3
    -28*mu*S^2*T^2*B^3
    +48*mu^2*S*T^2*B^3
    +2448*mu^4*S*B^3
    +1296*mu^4*T*B^3
    -40*mu*S^3*T*B^3
    -408*mu^2*S^2*T*B^3
    +1232*mu^3*S*T*B^3
    -432*mu^6*B^2
    +30*mu^2*S^4*B^2
    +224*mu^3*S^3*B^2
    +2*mu*S^2*T^3*B^2
    -6*mu^2*S*T^3*B^2
    -468*mu^4*S^2*B^2
    -162*mu^4*T^2*B^2
    +4*mu*S^3*T^2*B^2
    +136*mu^2*S^2*T^2*B^2
    -468*mu^3*S*T^2*B^2
    -1728*mu^5*S*B^2
    -864*mu^5*T*B^2
    +2*mu*S^4*T*B^2
    +156*mu^2*S^3*T*B^2
    +156*mu^3*S^2*T*B^2
    -2052*mu^4*S*T*B^2
    -28*mu^3*S^4*B
    -72*mu^4*S^3*B
    -20*mu^2*S^2*T^3*B
    +76*mu^3*S*T^3*B
    +432*mu^5*S^2*B
    +108*mu^5*T^2*B
    -32*mu^2*S^3*T^2*B
    -48*mu^3*S^2*T^2*B
    +576*mu^4*S*T^2*B
    +432*mu^6*S*B
    +216*mu^6*T*B
    -12*mu^2*S^4*T*B
    -136*mu^3*S^3*T*B
    +288*mu^4*S^2*T*B
    +1080*mu^5*S*T*B
    +9*mu^4*S^4
    +mu^2*S^2*T^4
    -4*mu^3*S*T^4
    +2*mu^2*S^3*T^3
    +6*mu^3*S^2*T^3
    -54*mu^4*S*T^3
    -108*mu^6*S^2
    -27*mu^6*T^2
    +mu^2*S^4*T^2
    +20*mu^3*S^3*T^2
    -45*mu^4*S^2*T^2
    -162*mu^5*S*T^2
    +10*mu^3*S^4*T
    +18*mu^4*S^3*T
    -162*mu^5*S^2*T
    -108*mu^6*S*T);
LandauEnvelopeDelta2 = sub(LandauEnvelopeDelta1,{S=>T,T=>S});
LandauEnvelopeDelta3 = sub(LandauEnvelopeDelta1,{T=>4*B-S-T});

-- Example 12, Eq. (24), with u=4M-s-t and sigma2, sigma3 as printed.
LandauEnvelopeUvar = 4*B-S-T;
LandauEnvelopeSigma2 = S*T+T*LandauEnvelopeUvar+LandauEnvelopeUvar*S;
LandauEnvelopeSigma3 = S*T*LandauEnvelopeUvar;
LandauEnvelopeDelta4 = (
    4*mu^3*LandauEnvelopeSigma3^2
    +64*mu^2*B^3*(mu-B)^4
    -LandauEnvelopeSigma3*(27*mu^4-2*mu^2*B^2+8*mu*B^3-B^4)*(mu-B)^2);
LandauEnvelopeDelta5 = (
    4096*B^12
    -65536*mu*B^11
    +475136*mu^2*B^10
    -2048*LandauEnvelopeSigma2*B^10
    -2064384*mu^3*B^9
    +24576*mu*LandauEnvelopeSigma2*B^9
    +2048*LandauEnvelopeSigma3*B^9
    +5988352*mu^4*B^8
    +256*LandauEnvelopeSigma2^2*B^8
    -147456*mu^2*LandauEnvelopeSigma2*B^8
    +14336*mu*LandauEnvelopeSigma3*B^8
    -12222464*mu^5*B^7
    -2048*mu*LandauEnvelopeSigma2^2*B^7
    +606208*mu^3*LandauEnvelopeSigma2*B^7
    -313344*mu^2*LandauEnvelopeSigma3*B^7
    -512*LandauEnvelopeSigma2*LandauEnvelopeSigma3*B^7
    +18006016*mu^6*B^6
    +15360*mu^2*LandauEnvelopeSigma2^2*B^6
    +128*LandauEnvelopeSigma3^2*B^6
    -1847296*mu^4*LandauEnvelopeSigma2*B^6
    +1783808*mu^3*LandauEnvelopeSigma3*B^6
    -8704*mu*LandauEnvelopeSigma2*LandauEnvelopeSigma3*B^6
    -19300352*mu^7*B^5
    -79872*mu^3*LandauEnvelopeSigma2^2*B^5
    +2560*mu*LandauEnvelopeSigma3^2*B^5
    +4096000*mu^5*LandauEnvelopeSigma2*B^5
    -5031936*mu^4*LandauEnvelopeSigma3*B^5
    +82432*mu^2*LandauEnvelopeSigma2*LandauEnvelopeSigma3*B^5
    +14946304*mu^8*B^4
    -1024*mu^2*LandauEnvelopeSigma2^3*B^4
    +230912*mu^4*LandauEnvelopeSigma2^2*B^4
    +27136*mu^2*LandauEnvelopeSigma3^2*B^4
    +32*LandauEnvelopeSigma2*LandauEnvelopeSigma3^2*B^4
    -6348800*mu^6*LandauEnvelopeSigma2*B^4
    +7350272*mu^5*LandauEnvelopeSigma3*B^4
    +1280*mu*LandauEnvelopeSigma2^2*LandauEnvelopeSigma3*B^4
    -390656*mu^3*LandauEnvelopeSigma2*LandauEnvelopeSigma3*B^4
    -8159232*mu^9*B^3
    +4096*mu^3*LandauEnvelopeSigma2^3*B^3
    -32*LandauEnvelopeSigma3^3*B^3
    -374784*mu^5*LandauEnvelopeSigma2^2*B^3
    -438784*mu^3*LandauEnvelopeSigma3^2*B^3
    -1408*mu*LandauEnvelopeSigma2*LandauEnvelopeSigma3^2*B^3
    +6602752*mu^7*LandauEnvelopeSigma2*B^3
    -4241408*mu^6*LandauEnvelopeSigma3*B^3
    -4096*mu^2*LandauEnvelopeSigma2^2*LandauEnvelopeSigma3*B^3
    +1171968*mu^4*LandauEnvelopeSigma2*LandauEnvelopeSigma3*B^3
    +2981888*mu^10*B^2
    -6144*mu^4*LandauEnvelopeSigma2^3*B^2
    +1184*mu*LandauEnvelopeSigma3^3*B^2
    +343040*mu^6*LandauEnvelopeSigma2^2*B^2
    +1443456*mu^4*LandauEnvelopeSigma3^2*B^2
    -5440*mu^2*LandauEnvelopeSigma2*LandauEnvelopeSigma3^2*B^2
    -4360192*mu^8*LandauEnvelopeSigma2*B^2
    -1185792*mu^7*LandauEnvelopeSigma3*B^2
    +43520*mu^3*LandauEnvelopeSigma2^2*LandauEnvelopeSigma3*B^2
    -2141696*mu^5*LandauEnvelopeSigma2*LandauEnvelopeSigma3*B^2
    -655360*mu^11*B
    +4096*mu^5*LandauEnvelopeSigma2^3*B
    -7072*mu^2*LandauEnvelopeSigma3^3*B
    -165888*mu^7*LandauEnvelopeSigma2^2*B
    -242688*mu^5*LandauEnvelopeSigma3^2*B
    +67200*mu^3*LandauEnvelopeSigma2*LandauEnvelopeSigma3^2*B
    +1646592*mu^9*LandauEnvelopeSigma2*B
    +1425408*mu^8*LandauEnvelopeSigma3*B
    -129024*mu^4*LandauEnvelopeSigma2^2*LandauEnvelopeSigma3*B
    +2366976*mu^6*LandauEnvelopeSigma2*LandauEnvelopeSigma3*B
    +65536*mu^12
    +LandauEnvelopeSigma3^4
    -1024*mu^6*LandauEnvelopeSigma2^3
    +13024*mu^3*LandauEnvelopeSigma3^3
    -48*mu*LandauEnvelopeSigma2*LandauEnvelopeSigma3^3
    +33024*mu^8*LandauEnvelopeSigma2^2
    -3433728*mu^6*LandauEnvelopeSigma3^2
    +768*mu^2*LandauEnvelopeSigma2^2*LandauEnvelopeSigma3^2
    -149472*mu^4*LandauEnvelopeSigma2*LandauEnvelopeSigma3^2
    -270336*mu^10*LandauEnvelopeSigma2
    +458752*mu^9*LandauEnvelopeSigma3
    -4096*mu^3*LandauEnvelopeSigma2^3*LandauEnvelopeSigma3
    +137472*mu^5*LandauEnvelopeSigma2^2*LandauEnvelopeSigma3
    -1276416*mu^7*LandauEnvelopeSigma2*LandauEnvelopeSigma3);

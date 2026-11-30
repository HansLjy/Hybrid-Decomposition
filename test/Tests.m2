path = prepend("src",path);
load "HybridDecomposition.m2";

load "test/TestHypersurfaceReconstruction.m2";
load "test/TestLandauLineIntersection.m2";
load "test/TestAcnodeDiscriminantReconstruction.m2";
load "test/TestSteinerRecordedRUR.m2";
load "test/TestSteinerDegree.m2";
load "test/TestSteinerFromScratch.m2";
load "test/TestSteinerReconstructionExperiment.m2";

end;

restart;
load("test/Tests.m2");

r = testAcnodeDiscriminantReconstruction();
print r;

r = testLandauDiscriminantReconstruction();
print r;

r = testAcnodeLineIntersection();
print r;

r = testLargeCoefficientCubicReconstruction();
print r#"Polynomial";
print r#"LineAttempts"
print "---- Lines ----";

scan (r#"Lines", (offset, direction) -> (
  << "Line: " << offset << " + t * " << direction << endl;
));

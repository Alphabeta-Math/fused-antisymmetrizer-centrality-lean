# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  FullCentrality["FullCentrality"]
  CentralRelativeNorm --> FullCentrality
  ParabolicAntisymmetrizer --> FullCentrality
  ExactParabolicCompression --> FullCentrality
  BlockParameterUnits --> FullCentrality
  ParabolicSymmetrizer --> FullCentrality
  HeckeStandardBasisMultiplication["HeckeStandardBasisMultiplication"]
  ParabolicSymmetrizer["ParabolicSymmetrizer"]
  ParabolicAntisymmetrizer["ParabolicAntisymmetrizer"]
  FusedAntisymmetrizerIdentification["FusedAntisymmetrizerIdentification"]
  HeckeStandardBasisMultiplication --> FusedAntisymmetrizerIdentification
  UniqueCollisionFreeDoubleCoset --> FusedAntisymmetrizerIdentification
  BlockParameterUnits["BlockParameterUnits"]
  RegularInductionDotEvaluation["RegularInductionDotEvaluation"]
  ParabolicSymmetrizer --> RegularInductionDotEvaluation
  TypedHeckeCurlEvaluation["TypedHeckeCurlEvaluation"]
  HeckeStandardBasisMultiplication --> TypedHeckeCurlEvaluation
  ParabolicAntisymmetrizer --> TypedHeckeCurlEvaluation
  RightCosetShuffleDichotomy --> TypedHeckeCurlEvaluation
  BalancedTensorUniversalProperty --> TypedHeckeCurlEvaluation
  ParabolicDoubleCosetMatrices["ParabolicDoubleCosetMatrices"]
  ClassicalParabolicMackeyDecomposition["ClassicalParabolicMackeyDecomposition"]
  ParabolicDoubleCosetMatrices --> ClassicalParabolicMackeyDecomposition
  ClosedMackeyComponentEvaluation["ClosedMackeyComponentEvaluation"]
  TypedHeckeCurlEvaluation --> ClosedMackeyComponentEvaluation
  ParabolicLengthAdditiveDecomposition --> ClosedMackeyComponentEvaluation
  BalancedTensorUniversalProperty --> ClosedMackeyComponentEvaluation
  ExactParabolicCompression --> ClosedMackeyComponentEvaluation
  FusedAntisymmetrizerIdentification --> ClosedMackeyComponentEvaluation
  CentralRelativeNorm["CentralRelativeNorm"]
  HeckeStandardBasisMultiplication --> CentralRelativeNorm
  RightCosetShuffleDichotomy --> CentralRelativeNorm
  RightCosetShuffleDichotomy["RightCosetShuffleDichotomy"]
  ParabolicLengthAdditiveDecomposition["ParabolicLengthAdditiveDecomposition"]
  ParabolicDoubleCosetMatrices --> ParabolicLengthAdditiveDecomposition
  MackeyCollisionCancellation["MackeyCollisionCancellation"]
  ParabolicLengthAdditiveDecomposition --> MackeyCollisionCancellation
  CollisionSimpleIntertwining --> MackeyCollisionCancellation
  ParabolicSymmetrizer --> MackeyCollisionCancellation
  ParabolicAntisymmetrizer --> MackeyCollisionCancellation
  BlockParameterUnits --> MackeyCollisionCancellation
  HeckeInversionAntiAutomorphism --> MackeyCollisionCancellation
  CollisionSimpleIntertwining["CollisionSimpleIntertwining"]
  HeckeInversionAntiAutomorphism["HeckeInversionAntiAutomorphism"]
  UniqueCollisionFreeDoubleCoset["UniqueCollisionFreeDoubleCoset"]
  ParabolicDoubleCosetMatrices --> UniqueCollisionFreeDoubleCoset
  InverseReplacementAfterSandwich["InverseReplacementAfterSandwich"]
  InverseLiftLengthTriangularity --> InverseReplacementAfterSandwich
  UniqueCollisionFreeDoubleCoset --> InverseReplacementAfterSandwich
  MackeyCollisionCancellation --> InverseReplacementAfterSandwich
  ParabolicDoubleCosetMatrices --> InverseReplacementAfterSandwich
  InverseLiftLengthTriangularity["InverseLiftLengthTriangularity"]
  ExactParabolicCompression["ExactParabolicCompression"]
  MackeyCollisionCancellation --> ExactParabolicCompression
  UniqueCollisionFreeDoubleCoset --> ExactParabolicCompression
  SurvivingNormSummand --> ExactParabolicCompression
  ParabolicCurlPoincareIndex --> ExactParabolicCompression
  ParabolicDoubleCosetMatrices --> ExactParabolicCompression
  SurvivingParabolicIntersection --> ExactParabolicCompression
  FusedAntisymmetrizerIdentification --> ExactParabolicCompression
  SurvivingParabolicIntersection["SurvivingParabolicIntersection"]
  ParabolicDoubleCosetMatrices --> SurvivingParabolicIntersection
  ParabolicLengthAdditiveDecomposition --> SurvivingParabolicIntersection
  UniqueCollisionFreeDoubleCoset --> SurvivingParabolicIntersection
  SurvivingNormSummand["SurvivingNormSummand"]
  SurvivingParabolicIntersection --> SurvivingNormSummand
  InverseReplacementAfterSandwich --> SurvivingNormSummand
  ParabolicSymmetrizer --> SurvivingNormSummand
  ParabolicCurlPoincareIndex["ParabolicCurlPoincareIndex"]
  SurvivingParabolicIntersection --> ParabolicCurlPoincareIndex
  EvaluatedStackedMapCommutation["EvaluatedStackedMapCommutation"]
  FullCentrality --> EvaluatedStackedMapCommutation
  TypedHeckeCurlEvaluation --> EvaluatedStackedMapCommutation
  ExactParabolicCompression --> EvaluatedStackedMapCommutation
  BlockParameterUnits --> EvaluatedStackedMapCommutation
  ClassicalCentralSubsetSum["ClassicalCentralSubsetSum"]
  ClassicalSubsetSandwich["ClassicalSubsetSandwich"]
  ClassicalCentralSubsetSum --> ClassicalSubsetSandwich
  FusedAntisymmetrizerIdentification --> ClassicalSubsetSandwich
  ClassicalParabolicCompression["ClassicalParabolicCompression"]
  ClassicalSubsetSandwich --> ClassicalParabolicCompression
  ParabolicCurlPoincareIndex --> ClassicalParabolicCompression
  FusedAntisymmetrizerIdentification --> ClassicalParabolicCompression
  SurvivingParabolicIntersection --> ClassicalParabolicCompression
  OneDimensionalIdealNormalization["OneDimensionalIdealNormalization"]
  TypeACoxeterPresentationAndLength["TypeACoxeterPresentationAndLength"]
  ParabolicMinimalRepresentatives["ParabolicMinimalRepresentatives"]
  ParabolicHeckeSubalgebra["ParabolicHeckeSubalgebra"]
  BalancedTensorUniversalProperty --> ParabolicHeckeSubalgebra
  BalancedTensorUniversalProperty["BalancedTensorUniversalProperty"]
  HeckeCanonicalTraceDuality["HeckeCanonicalTraceDuality"]
  SplitSymmetricTraceWeights["SplitSymmetricTraceWeights"]
  MatrixUnitHigmanTrace["MatrixUnitHigmanTrace"]
  RelativeNormCharacterFormula["RelativeNormCharacterFormula"]
  MatrixUnitHigmanTrace --> RelativeNormCharacterFormula
  HeckeCanonicalTraceDuality --> RelativeNormCharacterFormula
  SplitSymmetricTraceWeights --> RelativeNormCharacterFormula
  SignSchurNormalization["SignSchurNormalization"]
  RelativeNormCharacterFormula --> SignSchurNormalization
  ParabolicAntisymmetrizer --> SignSchurNormalization
  SplitSymmetricTraceWeights --> SignSchurNormalization
  FirstColumnSignRestriction["FirstColumnSignRestriction"]
  ParabolicAntisymmetrizer --> FirstColumnSignRestriction
  MinimalKernelSpectrum["MinimalKernelSpectrum"]
  FirstColumnSignRestriction --> MinimalKernelSpectrum
  SignSchurNormalization --> MinimalKernelSpectrum
  ExactParabolicCompression --> MinimalKernelSpectrum
  ParabolicSymmetrizer --> MinimalKernelSpectrum
  MinimalKernelGeneration["MinimalKernelGeneration"]
  MinimalKernelSpectrum --> MinimalKernelGeneration
  ParabolicSymmetrizer --> MinimalKernelGeneration
  SortedHorizontalStripPredecessor["SortedHorizontalStripPredecessor"]
  FullKernelGeneration["FullKernelGeneration"]
  MinimalKernelGeneration --> FullKernelGeneration
  SortedHorizontalStripPredecessor --> FullKernelGeneration
  ParabolicSymmetrizer --> FullKernelGeneration
  HeckeCanonicalTraceDuality --> FullKernelGeneration
  MinimalKernelSpectrum --> FullKernelGeneration
```

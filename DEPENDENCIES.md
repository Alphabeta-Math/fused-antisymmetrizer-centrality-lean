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
  FusedAntisymmetrizerIdentification --> FullCentrality
  HeckeStandardBasisMultiplication["HeckeStandardBasisMultiplication"]
  TypeACoxeterPresentationAndLength --> HeckeStandardBasisMultiplication
  ParabolicSymmetrizer["ParabolicSymmetrizer"]
  HeckeStandardBasisMultiplication --> ParabolicSymmetrizer
  BlockParameterUnits --> ParabolicSymmetrizer
  ParabolicHeckeSubalgebra --> ParabolicSymmetrizer
  ParabolicAntisymmetrizer["ParabolicAntisymmetrizer"]
  HeckeStandardBasisMultiplication --> ParabolicAntisymmetrizer
  ParabolicHeckeSubalgebra --> ParabolicAntisymmetrizer
  FusedAntisymmetrizerIdentification["FusedAntisymmetrizerIdentification"]
  HeckeStandardBasisMultiplication --> FusedAntisymmetrizerIdentification
  ParabolicSymmetrizer --> FusedAntisymmetrizerIdentification
  ParabolicAntisymmetrizer --> FusedAntisymmetrizerIdentification
  UniqueCollisionFreeDoubleCoset --> FusedAntisymmetrizerIdentification
  BlockParameterUnits["BlockParameterUnits"]
  RegularInductionDotEvaluation["RegularInductionDotEvaluation"]
  HeckeStandardBasisMultiplication --> RegularInductionDotEvaluation
  ParabolicSymmetrizer --> RegularInductionDotEvaluation
  ParabolicAntisymmetrizer --> RegularInductionDotEvaluation
  TypedHeckeCurlEvaluation["TypedHeckeCurlEvaluation"]
  HeckeStandardBasisMultiplication --> TypedHeckeCurlEvaluation
  ParabolicAntisymmetrizer --> TypedHeckeCurlEvaluation
  RightCosetShuffleDichotomy --> TypedHeckeCurlEvaluation
  ParabolicHeckeSubalgebra --> TypedHeckeCurlEvaluation
  BalancedTensorUniversalProperty --> TypedHeckeCurlEvaluation
  ParabolicDoubleCosetMatrices["ParabolicDoubleCosetMatrices"]
  TypeACoxeterPresentationAndLength --> ParabolicDoubleCosetMatrices
  ClassicalParabolicMackeyDecomposition["ClassicalParabolicMackeyDecomposition"]
  ParabolicDoubleCosetMatrices --> ClassicalParabolicMackeyDecomposition
  ParabolicHeckeSubalgebra --> ClassicalParabolicMackeyDecomposition
  BalancedTensorUniversalProperty --> ClassicalParabolicMackeyDecomposition
  ClosedMackeyComponentEvaluation["ClosedMackeyComponentEvaluation"]
  TypedHeckeCurlEvaluation --> ClosedMackeyComponentEvaluation
  ParabolicLengthAdditiveDecomposition --> ClosedMackeyComponentEvaluation
  ParabolicSymmetrizer --> ClosedMackeyComponentEvaluation
  BalancedTensorUniversalProperty --> ClosedMackeyComponentEvaluation
  ExactParabolicCompression --> ClosedMackeyComponentEvaluation
  FusedAntisymmetrizerIdentification --> ClosedMackeyComponentEvaluation
  ParabolicDoubleCosetMatrices --> ClosedMackeyComponentEvaluation
  CentralRelativeNorm["CentralRelativeNorm"]
  HeckeStandardBasisMultiplication --> CentralRelativeNorm
  RightCosetShuffleDichotomy --> CentralRelativeNorm
  ParabolicHeckeSubalgebra --> CentralRelativeNorm
  RightCosetShuffleDichotomy["RightCosetShuffleDichotomy"]
  TypeACoxeterPresentationAndLength --> RightCosetShuffleDichotomy
  ParabolicMinimalRepresentatives --> RightCosetShuffleDichotomy
  ParabolicLengthAdditiveDecomposition["ParabolicLengthAdditiveDecomposition"]
  ParabolicDoubleCosetMatrices --> ParabolicLengthAdditiveDecomposition
  ParabolicMinimalRepresentatives --> ParabolicLengthAdditiveDecomposition
  HeckeStandardBasisMultiplication --> ParabolicLengthAdditiveDecomposition
  ParabolicHeckeSubalgebra --> ParabolicLengthAdditiveDecomposition
  MackeyCollisionCancellation["MackeyCollisionCancellation"]
  ParabolicLengthAdditiveDecomposition --> MackeyCollisionCancellation
  CollisionSimpleIntertwining --> MackeyCollisionCancellation
  ParabolicSymmetrizer --> MackeyCollisionCancellation
  ParabolicAntisymmetrizer --> MackeyCollisionCancellation
  BlockParameterUnits --> MackeyCollisionCancellation
  HeckeInversionAntiAutomorphism --> MackeyCollisionCancellation
  CollisionSimpleIntertwining["CollisionSimpleIntertwining"]
  ParabolicDoubleCosetMatrices --> CollisionSimpleIntertwining
  TypeACoxeterPresentationAndLength --> CollisionSimpleIntertwining
  HeckeInversionAntiAutomorphism["HeckeInversionAntiAutomorphism"]
  HeckeStandardBasisMultiplication --> HeckeInversionAntiAutomorphism
  ParabolicSymmetrizer --> HeckeInversionAntiAutomorphism
  ParabolicAntisymmetrizer --> HeckeInversionAntiAutomorphism
  UniqueCollisionFreeDoubleCoset["UniqueCollisionFreeDoubleCoset"]
  ParabolicDoubleCosetMatrices --> UniqueCollisionFreeDoubleCoset
  ParabolicLengthAdditiveDecomposition --> UniqueCollisionFreeDoubleCoset
  InverseReplacementAfterSandwich["InverseReplacementAfterSandwich"]
  FusedAntisymmetrizerIdentification --> InverseReplacementAfterSandwich
  InverseLiftLengthTriangularity --> InverseReplacementAfterSandwich
  UniqueCollisionFreeDoubleCoset --> InverseReplacementAfterSandwich
  MackeyCollisionCancellation --> InverseReplacementAfterSandwich
  ParabolicDoubleCosetMatrices --> InverseReplacementAfterSandwich
  InverseLiftLengthTriangularity["InverseLiftLengthTriangularity"]
  FusedAntisymmetrizerIdentification --> InverseLiftLengthTriangularity
  HeckeStandardBasisMultiplication --> InverseLiftLengthTriangularity
  ExactParabolicCompression["ExactParabolicCompression"]
  CentralRelativeNorm --> ExactParabolicCompression
  MackeyCollisionCancellation --> ExactParabolicCompression
  UniqueCollisionFreeDoubleCoset --> ExactParabolicCompression
  SurvivingNormSummand --> ExactParabolicCompression
  ParabolicCurlPoincareIndex --> ExactParabolicCompression
  ParabolicDoubleCosetMatrices --> ExactParabolicCompression
  SurvivingParabolicIntersection --> ExactParabolicCompression
  FusedAntisymmetrizerIdentification --> ExactParabolicCompression
  ParabolicLengthAdditiveDecomposition --> ExactParabolicCompression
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
  TypeACoxeterPresentationAndLength --> ParabolicCurlPoincareIndex
  ParabolicLengthAdditiveDecomposition --> ParabolicCurlPoincareIndex
  EvaluatedStackedMapCommutation["EvaluatedStackedMapCommutation"]
  FullCentrality --> EvaluatedStackedMapCommutation
  TypedHeckeCurlEvaluation --> EvaluatedStackedMapCommutation
  ExactParabolicCompression --> EvaluatedStackedMapCommutation
  BlockParameterUnits --> EvaluatedStackedMapCommutation
  ClassicalCentralSubsetSum["ClassicalCentralSubsetSum"]
  RegularInductionDotEvaluation --> ClassicalCentralSubsetSum
  ClassicalSubsetSandwich["ClassicalSubsetSandwich"]
  ClassicalCentralSubsetSum --> ClassicalSubsetSandwich
  FusedAntisymmetrizerIdentification --> ClassicalSubsetSandwich
  ParabolicSymmetrizer --> ClassicalSubsetSandwich
  ClassicalParabolicCompression["ClassicalParabolicCompression"]
  ClassicalSubsetSandwich --> ClassicalParabolicCompression
  ParabolicCurlPoincareIndex --> ClassicalParabolicCompression
  FusedAntisymmetrizerIdentification --> ClassicalParabolicCompression
  SurvivingParabolicIntersection --> ClassicalParabolicCompression
  OneDimensionalIdealNormalization["OneDimensionalIdealNormalization"]
  TypeACoxeterPresentationAndLength["TypeACoxeterPresentationAndLength"]
  ParabolicMinimalRepresentatives["ParabolicMinimalRepresentatives"]
  ParabolicHeckeSubalgebra["ParabolicHeckeSubalgebra"]
  HeckeStandardBasisMultiplication --> ParabolicHeckeSubalgebra
  BalancedTensorUniversalProperty --> ParabolicHeckeSubalgebra
  BalancedTensorUniversalProperty["BalancedTensorUniversalProperty"]
  HeckeCanonicalTraceDuality["HeckeCanonicalTraceDuality"]
  HeckeStandardBasisMultiplication --> HeckeCanonicalTraceDuality
  SplitSymmetricTraceWeights["SplitSymmetricTraceWeights"]
  MatrixUnitHigmanTrace["MatrixUnitHigmanTrace"]
  SplitSymmetricTraceWeights --> MatrixUnitHigmanTrace
  RelativeNormCharacterFormula["RelativeNormCharacterFormula"]
  MatrixUnitHigmanTrace --> RelativeNormCharacterFormula
  HeckeCanonicalTraceDuality --> RelativeNormCharacterFormula
  ParabolicLengthAdditiveDecomposition --> RelativeNormCharacterFormula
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
  SplitSymmetricTraceWeights --> MinimalKernelSpectrum
  ParabolicSymmetrizer --> MinimalKernelSpectrum
  MinimalKernelGeneration["MinimalKernelGeneration"]
  MinimalKernelSpectrum --> MinimalKernelGeneration
  ParabolicSymmetrizer --> MinimalKernelGeneration
  SortedHorizontalStripPredecessor["SortedHorizontalStripPredecessor"]
  FullKernelGeneration["FullKernelGeneration"]
  MinimalKernelGeneration --> FullKernelGeneration
  SortedHorizontalStripPredecessor --> FullKernelGeneration
  FusedAntisymmetrizerIdentification --> FullKernelGeneration
  ParabolicSymmetrizer --> FullKernelGeneration
```

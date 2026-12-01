import Lean
import FusedCentrality.BalancedTensorUniversalProperty
import FusedCentrality.ParabolicMinimalRepresentatives
import FusedCentrality.TypeACoxeterPresentationAndLength
import FusedCentrality.BlockParameterUnits
import FusedCentrality.OneDimensionalIdealNormalization
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.RightCosetShuffleDichotomy
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.CollisionSimpleIntertwining
import FusedCentrality.ParabolicHeckeSubalgebra
import FusedCentrality.ParabolicAntisymmetrizer
import FusedCentrality.CentralRelativeNorm
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.ClassicalParabolicMackeyDecomposition
import FusedCentrality.TypedHeckeCurlEvaluation
import FusedCentrality.HeckeInversionAntiAutomorphism
import FusedCentrality.UniqueCollisionFreeDoubleCoset
import FusedCentrality.RegularInductionDotEvaluation
import FusedCentrality.MackeyCollisionCancellation
import FusedCentrality.SurvivingParabolicIntersection
import FusedCentrality.ClassicalCentralSubsetSum
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.ParabolicCurlPoincareIndex
import FusedCentrality.InverseLiftLengthTriangularity
import FusedCentrality.ClassicalSubsetSandwich
import FusedCentrality.InverseReplacementAfterSandwich
import FusedCentrality.ClassicalParabolicCompression
import FusedCentrality.SurvivingNormSummand
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.FullCentrality
import FusedCentrality.ClosedMackeyComponentEvaluation
import FusedCentrality.EvaluatedStackedMapCommutation

open Lean Elab Command

private def supplierModule (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => Name.anonymous

private partial def externalConstants (env : Environment) (owner : Name)
    (queue : List Name) (seen : NameSet) (externals : NameSet) :
    NameSet × NameSet :=
  match queue with
  | [] => (seen, externals)
  | name :: rest =>
    if seen.contains name then externalConstants env owner rest seen externals
    else
      let seen := seen.insert name
      if supplierModule env name == owner then
        let next := (env.find? name).map (fun ci => ci.getUsedConstantsAsSet.toList) |>.getD []
        externalConstants env owner (next ++ rest) seen externals
      else
        externalConstants env owner rest seen (externals.insert name)

private def inspect (name : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? name | throwError "missing {name}"
  let some value := ci.value? (allowOpaque := true) | throwError "no body for {name}"
  let owner := supplierModule env name
  let (all, ext) := externalConstants env owner value.getUsedConstants.toList {} {}
  for (tag, s) in [("S", ci.type.getUsedConstantsAsSet), ("P", ext), ("H", all)] do
    for c in s.toList do
      let mod := supplierModule env c
      if tag != "H" || mod == owner then
        let line := ((← findDeclarationRanges? c).map (·.range.pos.line)).getD 0
        liftIO <| IO.println s!"{name}\t{tag}\t{mod}\t{c}\t{line}"


run_cmd inspect `BalancedTensorUniversalProperty
run_cmd inspect `ParabolicMinimalRepresentatives
run_cmd inspect `TypeACoxeterPresentationAndLength
run_cmd inspect `BlockParameterUnits
run_cmd inspect `OneDimensionalIdealNormalization
run_cmd inspect `HeckeStandardBasisMultiplication
run_cmd inspect `RightCosetShuffleDichotomy
run_cmd inspect `ParabolicDoubleCosetMatrices
run_cmd inspect `CollisionSimpleIntertwining
run_cmd inspect `ParabolicHeckeSubalgebra
run_cmd inspect `ParabolicAntisymmetrizer
run_cmd inspect `CentralRelativeNorm
run_cmd inspect `ParabolicSymmetrizer
run_cmd inspect `ParabolicLengthAdditiveDecomposition
run_cmd inspect `ClassicalParabolicMackeyDecomposition
run_cmd inspect `TypedHeckeCurlEvaluation
run_cmd inspect `HeckeInversionAntiAutomorphism
run_cmd inspect `UniqueCollisionFreeDoubleCoset
run_cmd inspect `RegularInductionDotEvaluation
run_cmd inspect `MackeyCollisionCancellation
run_cmd inspect `SurvivingParabolicIntersection
run_cmd inspect `ClassicalCentralSubsetSum
run_cmd inspect `FusedAntisymmetrizerIdentification
run_cmd inspect `ParabolicCurlPoincareIndex
run_cmd inspect `InverseLiftLengthTriangularity
run_cmd inspect `ClassicalSubsetSandwich
run_cmd inspect `InverseReplacementAfterSandwich
run_cmd inspect `ClassicalParabolicCompression
run_cmd inspect `SurvivingNormSummand
run_cmd inspect `ExactParabolicCompression
run_cmd inspect `FullCentrality
run_cmd inspect `ClosedMackeyComponentEvaluation
run_cmd inspect `EvaluatedStackedMapCommutation

#print axioms BalancedTensorUniversalProperty
#print axioms ParabolicMinimalRepresentatives
#print axioms TypeACoxeterPresentationAndLength
#print axioms BlockParameterUnits
#print axioms OneDimensionalIdealNormalization
#print axioms HeckeStandardBasisMultiplication
#print axioms RightCosetShuffleDichotomy
#print axioms ParabolicDoubleCosetMatrices
#print axioms CollisionSimpleIntertwining
#print axioms ParabolicHeckeSubalgebra
#print axioms ParabolicAntisymmetrizer
#print axioms CentralRelativeNorm
#print axioms ParabolicSymmetrizer
#print axioms ParabolicLengthAdditiveDecomposition
#print axioms ClassicalParabolicMackeyDecomposition
#print axioms TypedHeckeCurlEvaluation
#print axioms HeckeInversionAntiAutomorphism
#print axioms UniqueCollisionFreeDoubleCoset
#print axioms RegularInductionDotEvaluation
#print axioms MackeyCollisionCancellation
#print axioms SurvivingParabolicIntersection
#print axioms ClassicalCentralSubsetSum
#print axioms FusedAntisymmetrizerIdentification
#print axioms ParabolicCurlPoincareIndex
#print axioms InverseLiftLengthTriangularity
#print axioms ClassicalSubsetSandwich
#print axioms InverseReplacementAfterSandwich
#print axioms ClassicalParabolicCompression
#print axioms SurvivingNormSummand
#print axioms ExactParabolicCompression
#print axioms FullCentrality
#print axioms ClosedMackeyComponentEvaluation
#print axioms EvaluatedStackedMapCommutation

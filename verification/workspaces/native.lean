import FusedCentrality.BlockParameterUnits
import FusedCentrality.OneDimensionalIdealNormalization
import FusedCentrality.TypeACoxeterPresentationAndLength
import FusedCentrality.ParabolicMinimalRepresentatives
import FusedCentrality.BalancedTensorUniversalProperty
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.RightCosetShuffleDichotomy
import FusedCentrality.CollisionSimpleIntertwining
import FusedCentrality.ParabolicHeckeSubalgebra
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.ParabolicAntisymmetrizer
import FusedCentrality.ClassicalParabolicMackeyDecomposition
import FusedCentrality.CentralRelativeNorm
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.RegularInductionDotEvaluation
import FusedCentrality.TypedHeckeCurlEvaluation
import FusedCentrality.HeckeInversionAntiAutomorphism
import FusedCentrality.UniqueCollisionFreeDoubleCoset
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.MackeyCollisionCancellation
import FusedCentrality.SurvivingParabolicIntersection
import FusedCentrality.ClassicalCentralSubsetSum
import FusedCentrality.InverseLiftLengthTriangularity
import FusedCentrality.ParabolicCurlPoincareIndex
import FusedCentrality.ClassicalSubsetSandwich
import FusedCentrality.InverseReplacementAfterSandwich
import FusedCentrality.ClassicalParabolicCompression
import FusedCentrality.SurvivingNormSummand
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.FullCentrality
import FusedCentrality.ClosedMackeyComponentEvaluation
import FusedCentrality.EvaluatedStackedMapCommutation

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem WorkspaceExact_BlockParameterUnits :
∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
      (∀ (i : Fin r) (j : Nat), 1 ≤ j → j ≤ k i → IsUnit (qInteger j)) ∧
      (∀ i : Fin r, IsUnit (qInteger (k i))) ∧
      ((∃ i : Fin r, 2 ≤ k i) →
        IsUnit (1 + (q : R) ^ 2) ∧ IsUnit ((q : R) + (↑(q⁻¹) : R)))
  := @BlockParameterUnits
#print axioms WorkspaceExact_BlockParameterUnits

theorem WorkspaceExact_OneDimensionalIdealNormalization :
(∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A] [IsSemisimpleRing A]
    (I : Ideal A) [Ideal.IsTwoSided I], Module.finrank K (↥I) = 1 →
    ∀ x : A, x ≠ 0 → Ideal.span ({x} : Set A) = I →
      x ∈ Subring.center A ∧
        ∃ (e : A) (c : K), e ≠ 0 ∧ IsIdempotentElem e ∧ e ∈ Subring.center A ∧
          (∀ f : A, IsIdempotentElem f → f ∈ Subring.center A → f * e = f → f = 0 ∨ f = e) ∧
          c ≠ 0 ∧ x = c • e) ∧
  (let x : MonoidAlgebra Complex (Equiv.Perm (Fin 2)) :=
    1 - MonoidAlgebra.single (Equiv.swap (0 : Fin 2) (1 : Fin 2)) 1
   let I := Ideal.span ({x} : Set (MonoidAlgebra Complex (Equiv.Perm (Fin 2))))
   Ideal.IsTwoSided I ∧ Module.finrank Complex (↥I) = 1 ∧
     x ≠ 0 ∧ x ^ 2 = (2 : Complex) • x ∧ ¬ IsIdempotentElem x)
  := @OneDimensionalIdealNormalization
#print axioms WorkspaceExact_OneDimensionalIdealNormalization

theorem WorkspaceExact_TypeACoxeterPresentationAndLength :
∀ (n : Nat), 2 ≤ n →
  let M := CoxeterMatrix.A (n - 1)
  let cs := CoxeterMatrix.toCoxeterSystem M
  let invCount := fun σ : Equiv.Perm (Fin n) =>
    Finset.card (Finset.filter
      (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1) Finset.univ)
  ∃ φ : CoxeterMatrix.Group M ≃* Equiv.Perm (Fin n),
    (∀ i : Fin (n - 1),
      φ (CoxeterSystem.simple cs i) =
        Equiv.swap (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)) ∧
    (∀ w : CoxeterMatrix.Group M, CoxeterSystem.length cs w = invCount (φ w)) ∧
    (∀ word : List (Fin (n - 1)), CoxeterSystem.IsReduced cs word ↔
      List.length word = invCount (φ (CoxeterSystem.wordProd cs word)))
  := @TypeACoxeterPresentationAndLength
#print axioms WorkspaceExact_TypeACoxeterPresentationAndLength

theorem WorkspaceExact_ParabolicMinimalRepresentatives :
∀ {S W : Type*} [Finite S] [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W),
  let length := CoxeterSystem.length cs
  let V := Finsupp S Real
  let rho := CoxeterSystem.geometricRepresentation cs
  let e : S → V := fun s => Finsupp.single s 1
  let roots : Set V := {a | ∃ (w : W) (s : S), rho w (e s) = a}
  let positiveRoots : Set V := {a | a ∈ roots ∧ ∀ s : S, 0 ≤ a s}
  let parabolic := CoxeterSystem.parabolic cs
  let _parabolicSpace : Set S → Submodule Real V :=
    fun J => Submodule.span Real (e '' J)
  let parabolicRoots : Set S → Set V :=
    fun J => {a | ∃ (u : W) (i : S), u ∈ parabolic J ∧ i ∈ J ∧ rho u (e i) = a}
  let _positiveParabolicRoots : Set S → Set V :=
    fun J => parabolicRoots J ∩ positiveRoots
  ∀ (I : Set S) (x : W),
    let coset : Set W := {y | ∃ u : W, u ∈ parabolic I ∧ y = x * u}
    let isMinimum : W → Prop :=
      fun d => d ∈ coset ∧ ∀ y : W, y ∈ coset → length d ≤ length y
    ∃ d : W, isMinimum d ∧
      (∀ y : W, isMinimum y → y = d) ∧
      ∃ u : W, u ∈ parabolic I ∧ x = d * u ∧ length x = length d + length u
  := @ParabolicMinimalRepresentatives
#print axioms WorkspaceExact_ParabolicMinimalRepresentatives

theorem WorkspaceExact_BalancedTensorUniversalProperty :
∀ (R : Type*) (M : Type*) (N : Type*) [Ring R]
  [AddCommGroup M] [AddCommGroup N] [Module (MulOpposite R) M] [Module R N],
  let F := Finsupp (Prod M N) Int
  let gen : Prod M N → F := fun p => Finsupp.single p 1
  let H : AddSubgroup F := AddSubgroup.closure
    { x | (∃ (m m' : M) (n : N),
        x = gen (m + m', n) - gen (m, n) - gen (m', n)) ∨
      (∃ (m : M) (n n' : N),
        x = gen (m, n + n') - gen (m, n) - gen (m, n')) ∨
      (∃ (r : R) (m : M) (n : N),
        x = gen (MulOpposite.op r • m, n) - gen (m, r • n)) }
  let T := HasQuotient.Quotient F H
  let τ : Prod M N → T := fun p => QuotientAddGroup.mk' H (gen p)
  ((∀ (m m' : M) (n : N), τ (m + m', n) = τ (m, n) + τ (m', n)) ∧
    (∀ (m : M) (n n' : N), τ (m, n + n') = τ (m, n) + τ (m, n')) ∧
    (∀ (r : R) (m : M) (n : N), τ (MulOpposite.op r • m, n) = τ (m, r • n))) ∧
  (∀ (A : Type*) [AddCommGroup A],
    let Bal := { b : Prod M N → A //
      (∀ (m m' : M) (n : N), b (m + m', n) = b (m, n) + b (m', n)) ∧
      (∀ (m : M) (n n' : N), b (m, n + n') = b (m, n) + b (m, n')) ∧
      (∀ (r : R) (m : M) (n : N), b (MulOpposite.op r • m, n) = b (m, r • n)) }
    (∀ b : Bal, ∃! lift : AddMonoidHom T A, ∀ m n, lift (τ (m, n)) = b.val (m, n)) ∧
    (∃ e : Equiv (AddMonoidHom T A) Bal, ∀ f p, (e f).val p = f (τ p)))
  := @BalancedTensorUniversalProperty
#print axioms WorkspaceExact_BalancedTensorUniversalProperty

theorem WorkspaceExact_HeckeStandardBasisMultiplication :
∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let cs := TauCeti.permCoxeterSystem m
    let s := CoxeterSystem.simple cs
    let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let c : R := (q : R) - (↑(q⁻¹) : R)
    let length := fun w : Equiv.Perm (Fin m) =>
      Finset.card (Finset.filter
        (fun p : Fin m × Fin m => p.1 < p.2 ∧ w p.2 < w p.1) Finset.univ)
    (∀ i : Fin (m - 1),
      (T i - algebraMap R H (q : R)) * (T i + algebraMap R H (↑(q⁻¹) : R)) = 0 ∧
      T i ^ 2 = 1 + c • T i) ∧
    (∀ i j : Fin (m - 1), (i : Nat) + 1 = j ∨ (j : Nat) + 1 = i →
      T i * T j * T i = T j * T i * T j) ∧
    (∀ i j : Fin (m - 1), (i : Nat) + 2 ≤ j ∨ (j : Nat) + 2 ≤ i →
      T i * T j = T j * T i) ∧
    (∀ (A : Type _) [Ring A] [Algebra R A] (f : Fin (m - 1) → A),
      (∀ i, f i ^ 2 = 1 + c • f i) →
      (∀ i j : Fin (m - 1), (i : Nat) + 1 = j → f i * f j * f i = f j * f i * f j) →
      (∀ i j : Fin (m - 1), (i : Nat) + 2 ≤ j → f i * f j = f j * f i) →
      ∃! F : H →ₐ[R] A, ∀ i, F (T i) = f i) ∧
    (∃ b : Module.Basis (Equiv.Perm (Fin m)) R H, ∀ w, b w = Tw w) ∧
    (∀ word : List (Fin (m - 1)), CoxeterSystem.IsReduced cs word →
      Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
    (∀ (i : Fin (m - 1)) (w : Equiv.Perm (Fin m)),
      (length (s i * w) = length w + 1 → T i * Tw w = Tw (s i * w)) ∧
      (length (s i * w) + 1 = length w → T i * Tw w = Tw (s i * w) + c • Tw w) ∧
      (length (w * s i) = length w + 1 → Tw w * T i = Tw (w * s i)) ∧
      (length (w * s i) + 1 = length w → Tw w * T i = Tw (w * s i) + c • Tw w))
  := @HeckeStandardBasisMultiplication
#print axioms WorkspaceExact_HeckeStandardBasisMultiplication

theorem WorkspaceExact_ParabolicDoubleCosetMatrices :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let entry := fun (α : Counts) (j : Fin 2) (i : Fin r) =>
      if j = 0 then α.val i else k i - α.val i
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    ∃ classify : Equiv (DoubleCoset.Quotient (P : Set W) (J : Set W)) Counts,
      (∀ (w : W) (j : Fin 2) (i : Fin r),
        entry (classify (DoubleCoset.mk P J w)) j i =
          Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A j))) ∧
      ∀ α : Counts, ∃ d : W,
        DoubleCoset.mk P J d = Equiv.symm classify α ∧
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) ∧
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected α i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected α i) ∧
        (∀ w : W, DoubleCoset.mk P J w = DoubleCoset.mk P J d →
          length d ≤ length w ∧ (length w = length d → w = d)) ∧
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
        K = TauCeti.fiberSubgroup (fun x : Fin m => (block x, part (Equiv.symm d x))) ∧
        Nonempty (MulEquiv (↥K)
          (∀ i : Fin r, Equiv.Perm (Fin (α.val i)) × Equiv.Perm (Fin (k i - α.val i))))
  := @ParabolicDoubleCosetMatrices
#print axioms WorkspaceExact_ParabolicDoubleCosetMatrices

theorem WorkspaceExact_RightCosetShuffleDichotomy :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ b : Fin r, 0 < k b),
    let m := Finset.sum Finset.univ k
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop := fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let J : Set (Fin (m - 1)) := {j |
      samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)}
    let D := CoxeterSystem.IsMinimalCosetRep cs J
    ∀ (i : Fin (m - 1)) (d : Equiv.Perm (Fin m)), D d →
      let s := CoxeterSystem.simple cs i
      let a := TauCeti.BraidGroup.strand i
      let b := TauCeti.BraidGroup.strandSucc i
      (∀ (x y : Fin m), x < y → samePart x y → d x < d y) ∧
      (¬ samePart (Equiv.symm d a) (Equiv.symm d b) →
        D (s * d) ∧ s * d ≠ d ∧ s * (s * d) = d) ∧
      (samePart (Equiv.symm d a) (Equiv.symm d b) →
        ∃ j ∈ J,
          let t := CoxeterSystem.simple cs j
          d (TauCeti.BraidGroup.strand j) = a ∧
          d (TauCeti.BraidGroup.strandSucc j) = b ∧
          s * d = d * t ∧
          CoxeterSystem.length cs (s * d) = CoxeterSystem.length cs (d * t) ∧
          CoxeterSystem.length cs (d * t) = CoxeterSystem.length cs d + 1)
  := @RightCosetShuffleDichotomy
#print axioms WorkspaceExact_RightCosetShuffleDichotomy

theorem WorkspaceExact_CollisionSimpleIntertwining :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let S := TauCeti.fiberSubgroup (fun x : Fin m =>
      if Fin.val x < r then (Option.none : Option (Fin m)) else Option.some x)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    ∀ (α : {α : Fin r → Nat // (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}),
      let selected := fun i : Fin r =>
        Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
      ∀ (d : W),
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
        ∀ (i : Fin r), 2 ≤ Subtype.val α i →
          ∃ (u v : Fin (m - 1)),
            let x := TauCeti.BraidGroup.strand u
            let y := TauCeti.BraidGroup.strandSucc u
            let s := CoxeterSystem.simple cs u
            let t := CoxeterSystem.simple cs v
            x ∈ selected i ∧ y ∈ selected i ∧
            d (TauCeti.BraidGroup.strand v) = x ∧
            d (TauCeti.BraidGroup.strandSucc v) = y ∧
            s ∈ P ∧ t ∈ S ∧ s * d = d * t ∧
            length (s * d) = length s + length d ∧
            length (d * t) = length d + length t
  := @CollisionSimpleIntertwining
#print axioms WorkspaceExact_CollisionSimpleIntertwining

noncomputable def WorkspaceExact_ParabolicHeckeSubalgebra :
∀ (S : Type _) [Finite S] (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let WJ := CoxeterSystem.parabolic cs J
  let Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  let Hrestricted := RingQuot relJ
  let Trestricted : JType → Hrestricted := fun j =>
    RingQuot.mkAlgHom R relJ (FreeAlgebra.ι R j)
  let generators : Set H := Set.range (fun j : JType => T j.val)
  let parabolicBasisVectors : Set H := Set.range (fun u : WJ => Tw u.val)
  let DR := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (CoxeterSystem.simple cs j.val * d)}
  let DL := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (d * CoxeterSystem.simple cs j.val)}
  Σ Hj : Subalgebra R H, Σ embedding : Hrestricted →ₐ[R] H,
    PProd
    (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (∀ x : H, ∃! coefficients : Finsupp DR Hj,
        Finsupp.sum coefficients (fun d k => k.val * Tw d.val) = x) ∧
      (∀ x : H, ∃! coefficients : Finsupp DL Hj,
        Finsupp.sum coefficients (fun d k => Tw d.val * k.val) = x)
    )
    ((∀ (M : Type _) [AddCommGroup M] [Module Hj M],
        Σ I : Type _, Σ addI : AddCommGroup I,
          letI : AddCommGroup I := addI
          Σ actI : Module H I,
            letI : Module H I := actI
            { pure : H → M → I //
              (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
              (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
              (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
              (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
              (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
                (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
                (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
                (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
                ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) }) ×
     (∀ (N : Type _) [AddCommGroup N] [Module H N],
        letI : Module R N := Module.compHom N (algebraMap R H)
        Σ actN : Module Hj N,
          letI : Module Hj N := actN
          PLift ((∀ (k : Hj) (n : N), k • n = k.val • n) ∧
            (∀ (r : R) (n : N), (algebraMap R Hj r) • n = r • n))))
  := @ParabolicHeckeSubalgebra
#print axioms WorkspaceExact_ParabolicHeckeSubalgebra

theorem WorkspaceExact_ParabolicSymmetrizer :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let P := TauCeti.fiberSubgroup block
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      (∀ i : Fin (m - 1), CoxeterSystem.simple cs i ∈ P →
        T i * e = (q : R) • e ∧ e * T i = (q : R) • e) ∧
      (∀ p : Equiv.Perm (Fin m), p ∈ P →
        Tw p * e = (q : R) ^ length p • e ∧
        e * Tw p = (q : R) ^ length p • e) ∧
      ∃ he : IsIdempotentElem e,
        (Subtype.val (1 : IsIdempotentElem.Corner he) : H) = e
  := @ParabolicSymmetrizer
#print axioms WorkspaceExact_ParabolicSymmetrizer

theorem WorkspaceExact_ParabolicAntisymmetrizer :
∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop :=
      fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let I : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let J : Set (Fin (m - 1)) :=
      {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
    let HJ := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
    let signWeight : R := -(↑(q⁻¹) : R)
    let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I signWeight
    (∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a) ∧
    a ∈ HJ ∧ (∀ b : HJ, Commute a (b : H))
  := @ParabolicAntisymmetrizer
#print axioms WorkspaceExact_ParabolicAntisymmetrizer

theorem WorkspaceExact_ClassicalParabolicMackeyDecomposition :
∀ (R : Type*) [CommRing R] (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
    (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : R)))),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    let balance := fun {U V L : Type} [Group U] [Group V] [Group L]
        (left : L →* U) (right : L →* V) =>
      show Setoid (U × V) from
        { r := fun x y => ∃ l : L, x.1 * left l⁻¹ = y.1 ∧ right l * x.2 = y.2
          iseqv := by
            constructor
            · intro x
              exact ⟨1, by simp, by simp⟩
            · rintro x y ⟨l, hl, hr⟩
              refine ⟨l⁻¹, ?_, ?_⟩
              · rw [← hl]
                simp [mul_assoc]
              · rw [← hr]
                simp [← mul_assoc]
            · rintro x y z ⟨l, hl, hr⟩ ⟨l', hl', hr'⟩
              refine ⟨l' * l, ?_, ?_⟩
              · rw [← hl', ← hl]
                simp [mul_assoc]
              · rw [← hr', ← hr]
                simp [mul_assoc] }
    let boundary := fun {U V L : Type} [Group U] [Group V] [Group L]
        (left : L →* U) (right : L →* V) (u : U) (v : V) =>
      Finsupp.lmapDomain R R
        (Quotient.map (sa := balance left right) (sb := balance left right)
          (fun x => (u * x.1, x.2 * v))
          (by
            rintro x y ⟨l, hl, hr⟩
            refine ⟨l, ?_, ?_⟩
            · change (u * x.1) * left l⁻¹ = u * y.1
              rw [mul_assoc, hl]
            · change right l * (x.2 * v) = y.2 * v
              rw [← mul_assoc, hr]))
    ∃ d : Counts → W,
      (∀ α : Counts,
        (∀ j : Fin 2, StrictMonoOn (d α) (A j : Set (Fin m))) ∧
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 0) = selected α i ∧
          B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 1) = B i \ selected α i)) ∧
      let conjugateJ := fun α : Counts =>
        Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj (d α))) J
      let K := fun α : Counts => P ⊓ conjugateJ α
      let left := fun α : Counts => Subgroup.inclusion (show K α ≤ P from inf_le_left)
      let right := fun α : Counts =>
        MonoidHom.comp
          (MulEquiv.toMonoidHom (MulEquiv.symm
            (MulEquiv.subgroupMap (MulAut.conj (d α)) J)))
          (Subgroup.inclusion (show K α ≤ conjugateJ α from inf_le_right))
      let ambientBalance := balance (MonoidHom.id W) (MonoidHom.id W)
      let summandBalance := fun α : Counts => balance (left α) (right α)
      let whole := Finsupp (Quotient ambientBalance) R
      let summand := fun α : Counts => Finsupp (Quotient (summandBalance α)) R
      letI : DecidableEq Counts := Classical.decEq Counts
      ∃ e : LinearEquiv (RingHom.id R) (DFinsupp summand) whole,
        (∀ (p : P) (j : J) (x : DFinsupp summand),
          e (DFinsupp.mapRange.linearMap
              (fun α => boundary (left α) (right α) p j) x) =
            boundary (MonoidHom.id W) (MonoidHom.id W) (p : W) (j : W) (e x)) ∧
        (∀ (α : Counts) (p : P) (j : J),
          e (DFinsupp.single α
              (Finsupp.single (Quotient.mk (summandBalance α) (p, j)) (1 : R))) =
            Finsupp.single
              (Quotient.mk ambientBalance ((p : W) * d α, (j : W))) (1 : R))
  := @ClassicalParabolicMackeyDecomposition
#print axioms WorkspaceExact_ClassicalParabolicMackeyDecomposition

theorem WorkspaceExact_CentralRelativeNorm :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop :=
      fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let J : Set (Fin (m - 1)) := {j |
      samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)}
    let Hj := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let D := CoxeterSystem.IsMinimalCosetRep cs J
    letI : DecidablePred D := Classical.decPred D
    let DJ := Finset.filter D (Finset.univ : Finset (Equiv.Perm (Fin m)))
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    ∀ (c : Hj), (∀ b : Hj, Commute c b) →
      let norm := Finset.sum DJ (fun d => Tw d * c.val * Tw (d⁻¹))
      ∀ h : TauCeti.TypeAHeckeAlgebra R q m, Commute norm h
  := @CentralRelativeNorm
#print axioms WorkspaceExact_CentralRelativeNorm

theorem WorkspaceExact_ParabolicLengthAdditiveDecomposition :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let PIndices : Set (Fin (m - 1)) :=
      {i | block (TauCeti.BraidGroup.strand i) = block (TauCeti.BraidGroup.strandSucc i)}
    let JIndices : Set (Fin (m - 1)) :=
      {i | part (TauCeti.BraidGroup.strand i) = part (TauCeti.BraidGroup.strandSucc i)}
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    let cell := fun (w : W) (j : Fin 2) (i : Fin r) =>
      B i ∩ Finset.map (Equiv.toEmbedding w) (A j)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) := DoubleCoset.mk P J
    let K := fun d : W => P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
    let isMinimum := fun (L : Subgroup W) (u : W) =>
      ∀ v : W, v ∈ L → length u ≤ length (u * v)
    let isFactorization := fun (d w p j : W) =>
      p ∈ P ∧ isMinimum (K d) p ∧ j ∈ J ∧
      w = p * d * j ∧ length w = length p + length d + length j
    P = CoxeterSystem.parabolic cs PIndices ∧
    J = CoxeterSystem.parabolic cs JIndices ∧
    ∃ d : Counts → W,
      (∀ α : Counts,
        (∀ j : Fin 2, StrictMonoOn (d α) (A j : Set (Fin m))) ∧
        (∀ i : Fin r, cell (d α) 0 i = selected α i ∧ cell (d α) 1 i = B i \ selected α i) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) ↔
          ∀ i : Fin r, Finset.card (cell w 0 i) = α.val i) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) →
          length (d α) ≤ length w ∧ (length w = length (d α) → w = d α)) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) →
          ∃ p j : W, isFactorization (d α) w p j) ∧
        (∀ w : W, (doubleCoset w = doubleCoset (d α) ∧ isMinimum J w) ↔
          ∃ u : W, u ∈ P ∧ isMinimum (K (d α)) u ∧
            w = u * d α ∧ length w = length u + length (d α))) ∧
      ∀ (R : Type*) [CommRing R] (q : Units R),
        let qInteger := fun j : Nat =>
          Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
        let QP := Finset.prod Finset.univ (fun i : Fin r =>
          Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
        IsUnit QP →
        let H := TauCeti.TypeAHeckeAlgebra R q m
        let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
        let HP : Subalgebra R H := TauCeti.TypeAHeckeAlgebra.parabolic q PIndices
        let HJ : Subalgebra R H := TauCeti.TypeAHeckeAlgebra.parabolic q JIndices
        let summand : Counts → Submodule R H := fun α =>
          Submodule.span R (Set.image Tw {w : W | doubleCoset w = doubleCoset (d α)})
        (∀ (α : Counts) (w p j : W), isFactorization (d α) w p j →
          Tw w = Tw p * Tw (d α) * Tw j) ∧
        ((q : R) ≠ 1 →
          iSupIndep summand ∧ iSup summand = (⊤ : Submodule R H) ∧
          ∀ (α : Counts) (x : H), x ∈ summand α →
            (∀ a : H, a ∈ HP → a * x ∈ summand α) ∧
            (∀ b : H, b ∈ HJ → x * b ∈ summand α))
  := @ParabolicLengthAdditiveDecomposition
#print axioms WorkspaceExact_ParabolicLengthAdditiveDecomposition

theorem WorkspaceExact_RegularInductionDotEvaluation :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let P := TauCeti.fiberSubgroup (fun x : Fin m =>
      (Equiv.symm (finSigmaFinEquiv (n := k)) x).1)
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strand i) < r ↔
          Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let WI := CoxeterSystem.parabolic cs I
      let WJ := CoxeterSystem.parabolic cs J
      let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I
        (-(↑(q⁻¹) : R))
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      letI : Fintype ↥WI := Fintype.ofFinite ↥WI
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let A := MonoidAlgebra R W
      let basis := MonoidAlgebra.of R W
      let admissible := fun (K : Subgroup W) (g : W) =>
        ∀ j : ↥K, Commute (Subtype.val j) g
      let dot := fun (K : Subgroup W) (g : {g : W // admissible K g}) =>
        LinearMap.mulRight A (basis (Subtype.val g))
      let regularLabel : W → {g : W // admissible (⊥ : Subgroup W) g} :=
        fun g => ⟨g, fun j => by
          have hj : (j : W) = 1 := Subgroup.mem_bot.mp j.property
          exact hj.symm ▸ Commute.one_left g⟩
      let regularDot := fun g : W => dot (⊥ : Subgroup W) (regularLabel g)
      let sign := fun w : W => ((↑(Equiv.Perm.sign w) : Int) : R)
      let heckeCoupon := LinearMap.mulRight H
      let braidCoupon := fun w : W => heckeCoupon (Tw w)
      let eCoupon := heckeCoupon e
      let eImage := LinearMap.range eCoupon
      (∀ (K : Subgroup W) (g : {g : W // admissible K g}) (b : MonoidAlgebra R ↥K) (x : A),
        let includeK := MonoidAlgebra.mapDomainAlgHom R R (Subgroup.subtype K)
        dot K g (x * includeK b) = dot K g x * includeK b) ∧
      (∀ (g : W) (x : A), regularDot g x = x * basis g) ∧
      (∀ (n : Nat) (g : Fin n → W) (c : Fin n → R),
        Finset.sum Finset.univ (fun i => c i • regularDot (g i)) =
          LinearMap.mulRight A (Finset.sum Finset.univ (fun i => c i • basis (g i)))) ∧
      (∀ labels : List A,
        List.foldl (fun f b =>
          LinearMap.comp
            (Finsupp.sum (MonoidAlgebra.coeff b) (fun g c => c • regularDot g)) f)
          (LinearMap.id : A →ₗ[A] A) labels =
          LinearMap.mulRight A (List.prod labels)) ∧
      (∀ w : ↥WI,
        (∃ g : {g : W // admissible WJ g}, Subtype.val g = Subtype.val w) ↔
          ∀ j : ↥WJ, Commute (Subtype.val j) (Subtype.val w)) ∧
      (3 ≤ r → ∃ w : ↥WI, ∃ j : ↥WJ, ¬ Commute (Subtype.val j) (Subtype.val w)) ∧
      (q = 1 →
        QP = (Nat.card ↥P : R) ∧
        ∃ (hP : IsUnit (Nat.card ↥P : R)) (specialize : H ≃ₐ[R] A),
          (∀ w : W, specialize (Tw w) = basis w) ∧
          Finset.sum Finset.univ (fun w : ↥WI => sign (Subtype.val w) • regularDot (Subtype.val w)) =
            LinearMap.mulRight A (specialize a) ∧
          (↑((IsUnit.unit hP)⁻¹) : R) • Finset.sum Finset.univ
            (fun p : ↥P => regularDot (Subtype.val p)) =
            LinearMap.mulRight A (specialize e)) ∧
      (IsIdempotentElem e ∧
        LinearMap.comp (Submodule.subtype eImage) (LinearMap.rangeRestrict eCoupon) = eCoupon ∧
        LinearMap.comp (LinearMap.rangeRestrict eCoupon) (Submodule.subtype eImage) =
          (LinearMap.id : eImage →ₗ[H] eImage)) ∧
      (q ≠ 1 →
        (∀ (w : W) (x : H), braidCoupon w x = x * Tw w) ∧
        ∀ (K : Set (Fin (m - 1))) (c : H),
          let B := TauCeti.TypeAHeckeAlgebra.parabolic q K
          (∀ (b : B) (x : H), heckeCoupon c (x * (b : H)) = heckeCoupon c x * (b : H)) ↔
            ∀ b : B, Commute (b : H) c)
  := @RegularInductionDotEvaluation
#print axioms WorkspaceExact_RegularInductionDotEvaluation

theorem WorkspaceExact_TypedHeckeCurlEvaluation :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun i => ((q : R) ^ 2) ^ i)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let I : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let samePart : Fin m → Fin m → Prop :=
      fun u v => (Fin.val u < r ↔ Fin.val v < r)
    let J : Set (Fin (m - 1)) := {i |
      samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
    let B := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum
      (q := q) cs I (-(↑(q⁻¹) : R))
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let D := CoxeterSystem.IsMinimalCosetRep cs J
    letI : DecidablePred D := Classical.decPred D
    let DJ := Finset.filter D (Finset.univ : Finset W)
    let Z := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
    let F := Finsupp (H × H) Int
    let gen : H × H → F := fun p => Finsupp.single p 1
    let K : AddSubgroup F := AddSubgroup.closure
      {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
        (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
        (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
    let Tensor := HasQuotient.Quotient F K
    let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' K (gen (u, v))
    let omega := Finset.sum DJ (fun d => pure (Tw d) (Tw (d⁻¹)))
    ∃ (left : H →+* AddMonoid.End Tensor)
      (right : MulOpposite H →+* AddMonoid.End Tensor),
      (∀ h u v, left h (pure u v) = pure (h * u) v) ∧
      (∀ h u v, right (MulOpposite.op h) (pure u v) = pure u (v * h)) ∧
      (∀ h k, Commute (left h) (right (MulOpposite.op k))) ∧
      (∀ h, left h omega = right (MulOpposite.op h) omega) ∧
      ∃ (cup : AddMonoidHom H Tensor) (coupon : AddMonoid.End Tensor)
        (cap : AddMonoidHom Tensor H),
        (∀ h, cup h = left h omega) ∧
        (∀ u v, coupon (pure u v) = pure (u * a) v) ∧
        (∀ u v, cap (pure u v) = u * v) ∧
        (∀ h k, cup (h * k) = left h (cup k) ∧
          cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
        (∀ h x, coupon (left h x) = left h (coupon x) ∧
          coupon (right (MulOpposite.op h) x) = right (MulOpposite.op h) (coupon x)) ∧
        (∀ h x, cap (left h x) = h * cap x ∧
          cap (right (MulOpposite.op h) x) = cap x * h) ∧
        AddMonoidHom.comp cap (AddMonoidHom.comp coupon cup) = AddMonoidHom.mulRight Z
  := @TypedHeckeCurlEvaluation
#print axioms WorkspaceExact_TypedHeckeCurlEvaluation

theorem WorkspaceExact_HeckeInversionAntiAutomorphism :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun b => ((q : R) ^ 2) ^ b)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (blockCoordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      ∃ reverse : AlgEquiv R H (MulOpposite H),
        (∀ w : W, reverse (Tw w) = MulOpposite.op (Tw w⁻¹)) ∧
        reverse a = MulOpposite.op a ∧ reverse e = MulOpposite.op e
  := @HeckeInversionAntiAutomorphism
#print axioms WorkspaceExact_HeckeInversionAntiAutomorphism

theorem WorkspaceExact_UniqueCollisionFreeDoubleCoset :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
      DoubleCoset.mk P J
    let firstRow := fun (w : W) (i : Fin r) =>
      Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A 0))
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    (∀ α : Counts, (∀ i : Fin r, α.val i ≤ 1) ↔ (∀ i : Fin r, α.val i = 1)) ∧
    ∃ gamma : W,
      (∀ (x : Fin m) (hx : x.val < r),
        gamma x = finSigmaFinEquiv (n := k) ⟨⟨x.val, hx⟩, ⟨0, hk ⟨x.val, hx⟩⟩⟩) ∧
      (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
      (∀ w : W, doubleCoset w = doubleCoset gamma ↔ ∀ i : Fin r, firstRow w i ≤ 1) ∧
      (∀ w : W, doubleCoset w = doubleCoset gamma →
        length gamma ≤ length w ∧ (length w = length gamma → w = gamma))
  := @UniqueCollisionFreeDoubleCoset
#print axioms WorkspaceExact_UniqueCollisionFreeDoubleCoset

theorem WorkspaceExact_FusedAntisymmetrizerIdentification :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let S := CoxeterSystem.parabolic cs I
      letI : Fintype ↥S := Fintype.ofFinite ↥S
      let weight := fun w : ↥S => (-(↑(q⁻¹) : R)) ^ length (Subtype.val w)
      let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let braidLift : Units H :=
        List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let sourceFused : H := Finset.sum Finset.univ (fun w : ↥S =>
        weight w • (e * (↑braidLift : H) * Tw (Subtype.val w) * (↑(braidLift⁻¹) : H) * e))
      let longestLength := r * (r - 1) / 2
      let laterAntisymmetrizer : H := Finset.sum Finset.univ (fun w : ↥S =>
        let l := length (Subtype.val w)
        ((-1 : R) ^ l * (q : R) ^ (longestLength - l)) • Tw (Subtype.val w))
      let laterFused : H :=
        e * (↑braidLift : H) * laterAntisymmetrizer * (↑(braidLift⁻¹) : H) * e
      ∃ gamma : Equiv.Perm (Fin m),
        (∀ (x : Fin m) (hx : x.val < r), gamma x = first ⟨x.val, hx⟩) ∧
        StrictMonoOn gamma {x : Fin m | r ≤ x.val} ∧
        Tw gamma = (↑braidLift : H) ∧
        let Gamma : Units H :=
          IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
        let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
        sourceFused = X ∧
        laterAntisymmetrizer = (q : R) ^ longestLength • a ∧
        ((∀ h : H, Commute laterFused (e * h * e)) ↔
          (∀ h : H, Commute X (e * h * e)))
  := @FusedAntisymmetrizerIdentification
#print axioms WorkspaceExact_FusedAntisymmetrizerIdentification

theorem WorkspaceExact_MackeyCollisionCancellation :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let inDoubleCoset := fun (L K : Subgroup W) (d w : W) =>
      ∃ p ∈ L, ∃ j ∈ K, w = p * d * j
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      ∀ (α : Counts) (d : W),
        let selected := fun i : Fin r =>
          Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
        (∃ i : Fin r, 2 ≤ Subtype.val α i) →
        (∀ w : W, inDoubleCoset P J d w →
          e * Tw w * a = 0) ∧
        (∀ v : W, inDoubleCoset J P d⁻¹ v →
          a * Tw v * e = 0)
  := @MackeyCollisionCancellation
#print axioms WorkspaceExact_MackeyCollisionCancellation

theorem WorkspaceExact_SurvivingParabolicIntersection :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
      DoubleCoset.mk P J
    let isMinimum := fun (L : Subgroup W) (u : W) =>
      ∀ v : W, v ∈ L → length u ≤ length (u * v)
    ∃ gamma : W,
      (∀ (x : Fin m) (hx : x.val < r), gamma x = firstPoint ⟨x.val, hx⟩) ∧
      (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
      let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
      K = P ⊓ fixingSubgroup W (Set.range firstPoint) ∧
      (∀ d : W, (doubleCoset d = doubleCoset gamma ∧ isMinimum J d) ↔
        ∃ u : W, u ∈ P ∧ isMinimum K u ∧ d = u * gamma) ∧
      ∀ u : W, u ∈ P → isMinimum K u →
        length (u * gamma) = length u + length gamma
  := @SurvivingParabolicIntersection
#print axioms WorkspaceExact_SurvivingParabolicIntersection

theorem WorkspaceExact_ClassicalCentralSubsetSum :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
    (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex)))),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let A := MonoidAlgebra Complex W
    let A_S : Finset (Fin m) → A := fun S =>
      Finset.sum
        (Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ)
        (fun w => MonoidAlgebra.single w ((Equiv.Perm.sign w : Int) : Complex))
    let C_r : A :=
      Finset.sum (Finset.powersetCard r (Finset.univ : Finset (Fin m))) A_S
    ∀ x : A, Commute C_r x
  := @ClassicalCentralSubsetSum
#print axioms WorkspaceExact_ClassicalCentralSubsetSum

theorem WorkspaceExact_InverseLiftLengthTriangularity :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    ∀ gamma : W,
      (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
      StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
      let Gamma : Units H :=
        IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
      (↑(Gamma⁻¹) : H) - Tw (gamma⁻¹) ∈
        Submodule.span R (Tw '' {v : W | length v < length gamma})
  := @InverseLiftLengthTriangularity
#print axioms WorkspaceExact_InverseLiftLengthTriangularity

theorem WorkspaceExact_ParabolicCurlPoincareIndex :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let block := fun x : Fin m => (blockCoordinates x).1
      let P := TauCeti.fiberSubgroup block
      let K := P ⊓ fixingSubgroup W (Set.range firstPoint)
      let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
      let isRepresentative := fun u : W =>
        u ∈ P ∧ ∀ v : W, v ∈ K → length u ≤ length (u * v)
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let representatives := Finset.filter isRepresentative (Finset.univ : Finset W)
      let weightedIndex := Finset.sum representatives (fun u => (q : R) ^ (2 * length u))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      weightedIndex = β ∧
        Subgroup.relIndex K P = Finset.prod Finset.univ k ∧
        ((q : R) = 1 → weightedIndex = (Subgroup.relIndex K P : R))
  := @ParabolicCurlPoincareIndex
#print axioms WorkspaceExact_ParabolicCurlPoincareIndex

theorem WorkspaceExact_ClassicalSubsetSandwich :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
    ∀ (hQP : IsUnit QP),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let A := MonoidAlgebra Complex W
      let basis := MonoidAlgebra.of Complex W
      let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
      let P := TauCeti.fiberSubgroup block
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : A := (↑((IsUnit.unit hQP)⁻¹) : Complex) •
        Finset.sum Finset.univ (fun p : ↥P => basis (Subtype.val p))
      let subsets := Finset.powersetCard r (Finset.univ : Finset (Fin m))
      let supported := fun S : Finset (Fin m) =>
        Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ
      let sign := fun w : W => ((Equiv.Perm.sign w : Int) : Complex)
      let A_S : Finset (Fin m) → A := fun S =>
        Finset.sum (supported S) (fun w => MonoidAlgebra.single w (sign w))
      let C_r : A := Finset.sum subsets A_S
      let initial := Finset.filter (fun x : Fin m => x.val < r) Finset.univ
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let gamma : W :=
        List.prod (List.map (CoxeterSystem.simple (TauCeti.permCoxeterSystem m)) word)
      let X : A := e * basis gamma * A_S initial * basis (gamma⁻¹) * e
      let act := fun (g : W) (S : Finset (Fin m)) => Finset.image (fun x => g x) S
      let collision := fun S : Finset (Fin m) =>
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ block x = block y
      let transversal := fun S : Finset (Fin m) =>
        ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
      let G : Subgroup W := ⊤
      let regular : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup W) G :=
        MackeyDiagrams.ConjEmbedding.ofConjugator (1 : W) (fun _ => Subgroup.mem_top _)
      let subsetLabel : Finset (Fin m) → MackeyDiagrams.DotLabel Complex regular regular :=
        fun S => Finset.sum (supported S) (fun w =>
          Finsupp.single (OwnerReuse.regularSourceDot regular ⟨w, Subgroup.mem_top w⟩) (sign w))
      let totalLabel := Finset.sum subsets subsetLabel
      let transport : (↥G →₀ Complex) ≃ₗ[Complex] A :=
        LinearEquiv.trans
          (Finsupp.domLCongr (R := Complex) (MulEquiv.toEquiv (Subgroup.topEquiv (G := W))))
          (LinearEquiv.symm (MonoidAlgebra.coeffLinearEquiv Complex))
      let toAlgebra : (↥G →₀ Complex) →ₗ[Complex] A := LinearEquiv.toLinearMap transport
      let fromAlgebra : A →ₗ[Complex] (↥G →₀ Complex) :=
        LinearEquiv.toLinearMap (LinearEquiv.symm transport)
      let evaluate : MackeyDiagrams.DotLabel Complex regular regular → A →ₗ[Complex] A :=
        fun label =>
          let drawing := MackeyDiagrams.DotLabel.upDrawing label
          let eval : (↥G →₀ Complex) →ₗ[Complex] (↥G →₀ Complex) :=
            MackeyDiagrams.Biset.Hom.toLinearMap
              (MackeyDiagrams.ScopedDiagram.eval (MackeyDiagrams.LabelledDrawing.interpret drawing))
          LinearMap.comp toAlgebra (LinearMap.comp eval fromAlgebra)
      let compress := fun label =>
        LinearMap.comp (LinearMap.mulRight Complex e)
          (LinearMap.comp (evaluate label) (LinearMap.mulRight Complex e))
      (∀ S ∈ subsets, evaluate (subsetLabel S) = LinearMap.mulRight Complex (A_S S)) ∧
      evaluate totalLabel = LinearMap.mulRight Complex C_r ∧
      (∀ (g : W) (S : Finset (Fin m)), S ∈ subsets →
        basis g * A_S S * basis (g⁻¹) = A_S (act g S)) ∧
      (∀ x : A, Commute C_r x) ∧
      (∀ S ∈ subsets, collision S → e * A_S S * e = 0) ∧
      (∀ S ∈ subsets, ¬ collision S → transversal S) ∧
      (∀ S T : Finset (Fin m), transversal S → transversal T →
        ∃ p : ↥P, act (Subtype.val p) S = T) ∧
      (∀ S ∈ subsets, transversal S →
        e * A_S S * e = X ∧ compress (subsetLabel S) = LinearMap.mulRight Complex X)
  := @ClassicalSubsetSandwich
#print axioms WorkspaceExact_ClassicalSubsetSandwich

theorem WorkspaceExact_InverseReplacementAfterSandwich :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      ∀ gamma : W,
        (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
        StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
        let Gamma : Units H :=
          IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
        let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
        a * (↑(Gamma⁻¹) : H) * e = a * Tw (gamma⁻¹) * e ∧
        X = e * Tw gamma * a * Tw (gamma⁻¹) * e
  := @InverseReplacementAfterSandwich
#print axioms WorkspaceExact_InverseReplacementAfterSandwich

theorem WorkspaceExact_ClassicalParabolicCompression :
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
    ∀ (hQP : IsUnit QP),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let A := MonoidAlgebra Complex W
      let basis := MonoidAlgebra.of Complex W
      let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
      let firstPoint := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup block
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : A := (↑((IsUnit.unit hQP)⁻¹) : Complex) •
        Finset.sum Finset.univ (fun p : ↥P => basis (Subtype.val p))
      let subsets := Finset.powersetCard r (Finset.univ : Finset (Fin m))
      let supported := fun S : Finset (Fin m) =>
        Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ
      let sign := fun w : W => ((Equiv.Perm.sign w : Int) : Complex)
      let A_S : Finset (Fin m) → A := fun S =>
        Finset.sum (supported S) (fun w => MonoidAlgebra.single w (sign w))
      let C_r : A := Finset.sum subsets A_S
      let initial := Finset.filter (fun x : Fin m => x.val < r) Finset.univ
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let gamma : W :=
        List.prod (List.map (CoxeterSystem.simple (TauCeti.permCoxeterSystem m)) word)
      let X : A := e * basis gamma * A_S initial * basis (gamma⁻¹) * e
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let J := TauCeti.fiberSubgroup part
      let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
      let transversal := fun S : Finset (Fin m) =>
        ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
      letI : DecidablePred transversal := Classical.decPred transversal
      let beta := Finset.prod Finset.univ k
      e * C_r * e = (beta : Complex) • X ∧
      K = P ⊓ _root_.fixingSubgroup W (Set.range firstPoint) ∧
      Subgroup.relIndex K P = beta ∧
      Finset.card (Finset.filter transversal subsets) = beta
  := @ClassicalParabolicCompression
#print axioms WorkspaceExact_ClassicalParabolicCompression

theorem WorkspaceExact_SurvivingNormSummand :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      ∀ gamma : W,
        (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
        StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
        let Gamma : Units H :=
          IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
        let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
        let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
        let J := TauCeti.fiberSubgroup part
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
        ∀ (u : W), u ∈ P → (∀ v : W, v ∈ K → length u ≤ length (u * v)) →
          let d := u * gamma
          let summand := e * Tw d * a * Tw (d⁻¹) * e
          let factored := e * Tw u * Tw gamma * a * Tw (gamma⁻¹) * Tw (u⁻¹) * e
          summand = factored ∧ factored = (q : R) ^ (2 * length u) • X
  := @SurvivingNormSummand
#print axioms WorkspaceExact_SurvivingNormSummand

theorem WorkspaceExact_ExactParabolicCompression :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let samePart : Fin m → Fin m → Prop :=
        fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let isRepresentative := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let DJ := Finset.filter isRepresentative (Finset.univ : Finset W)
      let Z : H := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      e * Z * e = beta • X
  := @ExactParabolicCompression
#print axioms WorkspaceExact_ExactParabolicCompression

theorem WorkspaceExact_FullCentrality :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      ∃ (he : IsIdempotentElem e) (x : IsIdempotentElem.Corner he),
        (Subtype.val x : H) = X ∧ x ∈ Set.center (IsIdempotentElem.Corner he)
  := @FullCentrality
#print axioms WorkspaceExact_FullCentrality

theorem WorkspaceExact_ClosedMackeyComponentEvaluation :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let blocks := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
      let parts := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let J := TauCeti.fiberSubgroup part
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let JIndices : Set (Fin (m - 1)) := {i |
        (Fin.val (TauCeti.BraidGroup.strand i) < r ↔
          Fin.val (TauCeti.BraidGroup.strandSucc i) < r)}
      let B := TauCeti.TypeAHeckeAlgebra.parabolic q JIndices
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype P := Fintype.ofFinite P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum
        (q := q) cs I (-(↑(q⁻¹) : R))
      let D := CoxeterSystem.IsMinimalCosetRep cs JIndices
      letI : DecidablePred D := Classical.decPred D
      let DJ := Finset.filter D (Finset.univ : Finset W)
      let Z := Finset.sum DJ (fun w => Tw w * a * Tw (w⁻¹))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      letI : Finite Counts := Finite.of_injective
        (fun α : Counts => fun i : Fin r =>
          (⟨α.val i, Nat.lt_succ_of_le (α.property.1 i)⟩ : Fin (k i + 1)))
        (fun _ _ h => Subtype.ext (funext (fun i =>
          congrArg Fin.val (congrFun h i))))
      letI : Fintype Counts := Fintype.ofFinite Counts
      let transversal : Counts := ⟨fun _ => 1, fun i => Nat.succ_le_of_lt (hk i), by
        simp⟩
      let selected := fun (α : Counts) (i : Fin r) =>
        Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (blocks i)
      let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
        DoubleCoset.mk P J
      letI : DecidableEq (DoubleCoset.Quotient (P : Set W) (J : Set W)) :=
        Classical.decEq _
      let F := Finsupp (H × H) Int
      let gen : H × H → F := fun p => Finsupp.single p 1
      let rels : AddSubgroup F := AddSubgroup.closure
        {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
          (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
          (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
      let Tensor := HasQuotient.Quotient F rels
      let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' rels (gen (u, v))
      let omega := Finset.sum DJ (fun w => pure (Tw w) (Tw (w⁻¹)))
      ∃ d : Counts → W,
        (∀ α : Counts,
          (∀ j : Fin 2, StrictMonoOn (d α) (parts j : Set (Fin m))) ∧
          (∀ i : Fin r,
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 0) = selected α i ∧
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 1) =
              blocks i \ selected α i)) ∧
        let Γ := IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs (d transversal))
        let X := e * (Γ : H) * a * (↑(Γ⁻¹) : H) * e
        let project := fun α : Counts =>
          Module.Basis.constr (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
            (fun w => if doubleCoset w = doubleCoset (d α) then Tw w else 0)
        let partialNorm := fun α : Counts =>
          Finset.sum (Finset.filter (fun w => doubleCoset w = doubleCoset (d α)) DJ)
            (fun w => e * Tw w * a * Tw (w⁻¹) * e)
        let eCoupon := LinearMap.mulRight H e
        ∃ (left : H →+* AddMonoid.End Tensor)
          (right : MulOpposite H →+* AddMonoid.End Tensor)
          (cup : AddMonoidHom H Tensor)
          (projectFirst : Counts → AddMonoid.End Tensor)
          (insert : AddMonoid.End Tensor)
          (cap : AddMonoidHom Tensor H)
          (component : Counts → LinearMap (RingHom.id H) H H),
          (∀ (h u v : H), left h (pure u v) = pure (h * u) v) ∧
          (∀ (h u v : H), right (MulOpposite.op h) (pure u v) = pure u (v * h)) ∧
          (∀ h k : H, Commute (left h) (right (MulOpposite.op k))) ∧
          (∀ h : H, cup h = left h omega) ∧
          (∀ h k : H,
            cup (h * k) = left h (cup k) ∧
            cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
          (∀ (α : Counts) (u v : H),
            projectFirst α (pure u v) = pure (project α u) v) ∧
          (∀ u v : H, insert (pure u v) = pure (u * a) v) ∧
          (∀ u v : H, cap (pure u v) = u * v) ∧
          (∀ (h : H) (x : Tensor),
            insert (left h x) = left h (insert x) ∧
            insert (right (MulOpposite.op h) x) = right (MulOpposite.op h) (insert x)) ∧
          (∀ (h : H) (x : Tensor),
            cap (left h x) = h * cap x ∧
            cap (right (MulOpposite.op h) x) = cap x * h) ∧
          (∀ (α : Counts) (h : H),
            component α h = eCoupon (cap (insert (left (eCoupon h) (projectFirst α (cup 1)))))) ∧
          (∀ α : Counts, component α = LinearMap.mulRight H (partialNorm α)) ∧
          LinearMap.mulRight H (e * Z * e) = Finset.sum Finset.univ component ∧
          Finset.sum Finset.univ component = β • LinearMap.mulRight H X
  := @ClosedMackeyComponentEvaluation
#print axioms WorkspaceExact_ClosedMackeyComponentEvaluation

theorem WorkspaceExact_EvaluatedStackedMapCommutation :
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let samePart : Fin m → Fin m → Prop :=
        fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let isRepresentative := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let DJ := Finset.filter isRepresentative (Finset.univ : Finset W)
      let Z : H := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let Rmul := LinearMap.mulRight H
      let eZe := e * Z * e
      ∀ y ∈ Set.range (fun h : H => e * h * e),
        LinearMap.comp (Rmul y) (Rmul X) =
          Ring.inverse beta • LinearMap.comp (Rmul y) (Rmul eZe) ∧
        Ring.inverse beta • LinearMap.comp (Rmul y) (Rmul eZe) =
          Ring.inverse beta • LinearMap.comp (Rmul eZe) (Rmul y) ∧
        Ring.inverse beta • LinearMap.comp (Rmul eZe) (Rmul y) =
          LinearMap.comp (Rmul X) (Rmul y)
  := @EvaluatedStackedMapCommutation
#print axioms WorkspaceExact_EvaluatedStackedMapCommutation

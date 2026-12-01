import FusedCentrality.BlockParameterUnits
import FusedCentrality.TypeACoxeterPresentationAndLength
import FusedCentrality.ParabolicMinimalRepresentatives
import FusedCentrality.BalancedTensorUniversalProperty
import FusedCentrality.SplitSymmetricTraceWeights
import FusedCentrality.SortedHorizontalStripPredecessor
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.RightCosetShuffleDichotomy
import FusedCentrality.MatrixUnitHigmanTrace
import FusedCentrality.CollisionSimpleIntertwining
import FusedCentrality.ParabolicHeckeSubalgebra
import FusedCentrality.HeckeCanonicalTraceDuality
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.ParabolicAntisymmetrizer
import FusedCentrality.CentralRelativeNorm
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.HeckeInversionAntiAutomorphism
import FusedCentrality.UniqueCollisionFreeDoubleCoset
import FusedCentrality.RelativeNormCharacterFormula
import FusedCentrality.FirstColumnSignRestriction
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.MackeyCollisionCancellation
import FusedCentrality.SurvivingParabolicIntersection
import FusedCentrality.SignSchurNormalization
import FusedCentrality.InverseLiftLengthTriangularity
import FusedCentrality.ParabolicCurlPoincareIndex
import FusedCentrality.InverseReplacementAfterSandwich
import FusedCentrality.SurvivingNormSummand
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.FullCentrality
import FusedCentrality.MinimalKernelSpectrum
import FusedCentrality.MinimalKernelGeneration
import FusedCentrality.FullKernelGeneration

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

theorem WorkspaceExact_SplitSymmetricTraceWeights :
∀ {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {Λ : Type*} [Fintype Λ] {d : Λ → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    (split : A ≃ₐ[K] (∀ i, Matrix (d i) (d i) K))
    (τ : A →ₗ[K] K),
    (∀ a b : A, τ (a * b) = τ (b * a)) →
    (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) →
    ∃ s : Λ → Kˣ, ∀ a : A,
      τ a = Finset.sum Finset.univ
        (fun i => (↑(s i) : K)⁻¹ * Matrix.trace (split a i))
  := @SplitSymmetricTraceWeights
#print axioms WorkspaceExact_SplitSymmetricTraceWeights

theorem WorkspaceExact_SortedHorizontalStripPredecessor :
∀ (N n : Nat) (_ : 2 ≤ N),
  let r := N + 1
  ∀ (_ : r < n) (k : Fin n → Nat),
    let blockSize := fun i : Nat => if h : i < n then k ⟨i, h⟩ else 0
    let blockPrefix := fun a : Nat => Finset.sum (Finset.range a) blockSize
    let rowPrefix := fun (shape : YoungDiagram) (a : Nat) =>
      Finset.sum (Finset.range a) (YoungDiagram.rowLen shape)
    ∀ (_ : Antitone k) (_ : ∀ i : Fin n, 0 < k i) (lam : YoungDiagram),
      YoungDiagram.card lam = blockPrefix n →
      (∀ a : Nat, blockPrefix a ≤ rowPrefix lam a) →
      r ≤ YoungDiagram.colLen lam 0 →
      ∃ mu : YoungDiagram,
        YoungDiagram.card mu = blockPrefix (n - 1) ∧
        (∀ a : Nat, blockPrefix (Nat.min a (n - 1)) ≤ rowPrefix mu a) ∧
        (∀ i : Nat, YoungDiagram.rowLen lam (i + 1) ≤ YoungDiagram.rowLen mu i ∧
          YoungDiagram.rowLen mu i ≤ YoungDiagram.rowLen lam i) ∧
        Finset.card (YoungDiagram.cells lam \ YoungDiagram.cells mu) = blockSize (n - 1) ∧
        r ≤ YoungDiagram.colLen mu 0
  := @SortedHorizontalStripPredecessor
#print axioms WorkspaceExact_SortedHorizontalStripPredecessor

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

theorem WorkspaceExact_MatrixUnitHigmanTrace :
∀ {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {Λ : Type*} [Fintype Λ] {d : Λ → Type*}
    [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)] [∀ ℓ, Nonempty (d ℓ)]
    (split : A ≃ₐ[K] (∀ ℓ, Matrix (d ℓ) (d ℓ) K))
    (τ : A →ₗ[K] K) (s : Λ → Kˣ),
    (∀ a b : A, τ (a * b) = τ (b * a)) →
    (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) →
    (∀ a : A, τ a = Finset.sum Finset.univ
      (fun ℓ => (↑(s ℓ) : K)⁻¹ * Matrix.trace (split a ℓ))) →
    ∀ {ι : Type*} [Fintype ι] (x y : Module.Basis ι K A),
      (∀ j, τ (x j * y j) = 1) →
      (∀ i j, i ≠ j → τ (x i * y j) = 0) →
      ∀ b : A,
        let C : A := Finset.sum Finset.univ (fun j => x j * b * y j)
        (∀ {κ : Type*} [Fintype κ] (x' y' : Module.Basis κ K A),
          (∀ j, τ (x' j * y' j) = 1) →
          (∀ i j, i ≠ j → τ (x' i * y' j) = 0) →
          C = Finset.sum Finset.univ (fun j => x' j * b * y' j)) ∧
        (∀ ℓ, split C ℓ =
          ((↑(s ℓ) : K) * Matrix.trace (split b ℓ)) • (1 : Matrix (d ℓ) (d ℓ) K))
  := @MatrixUnitHigmanTrace
#print axioms WorkspaceExact_MatrixUnitHigmanTrace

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

theorem WorkspaceExact_HeckeCanonicalTraceDuality :
let traceFacts := fun (K : Type) [Field K] (q : Units K) =>
  let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
  let Tw := fun m : Nat => TauCeti.TypeAHeckeAlgebra.Tw q (TauCeti.permCoxeterSystem m)
  let τ := fun m : Nat =>
    Module.Basis.coord
      (TauCeti.TypeAHeckeAlgebra.basisTw q (TauCeti.permCoxeterSystem m)) 1
  (∀ m : Nat,
    (∀ w : Equiv.Perm (Fin m), τ m (Tw m w) = if w = 1 then (1 : K) else 0) ∧
    (∀ v w : Equiv.Perm (Fin m),
      τ m (Tw m v * Tw m (w⁻¹)) = if v = w then (1 : K) else 0) ∧
    (∀ x y : H m, τ m (x * y) = τ m (y * x)) ∧
    (∀ x : H m, (∀ y : H m, τ m (x * y) = 0) ↔ x = 0)) ∧
  (∀ r s : Nat,
    let ι : TensorProduct K (H r) (H s) →ₐ[K] H (r + s) :=
      Algebra.TensorProduct.lift
        (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
    LinearMap.comp (τ (r + s)) (AlgHom.toLinearMap ι) =
      LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
        (TensorProduct.map (τ r) (τ s)))
(∀ q : Units Complex,
  (∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d = 1 → (q : Complex) ^ 2 = 1) →
  traceFacts Complex q) ∧
traceFacts (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  := @HeckeCanonicalTraceDuality
#print axioms WorkspaceExact_HeckeCanonicalTraceDuality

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

theorem WorkspaceExact_RelativeNormCharacterFormula :
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N) (s : Nat),
    let r := N + 1
    let m := r + s
    let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
    let B := TensorProduct K (H r) (H s)
    let inclusion : B →ₐ[K] H m :=
      Algebra.TensorProduct.lift
        (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
    let cs := TauCeti.permCoxeterSystem m
    let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
    letI : DecidablePred minimum := Classical.decPred minimum
    let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
    let Tw : Equiv.Perm (Fin m) → H m := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let Tableau := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)
    let row := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
    let split := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
        (fun d hd _ => regular d hd)
    let block := fun (n : Nat) (lam : Nat.Partition n) =>
      LinearMap.comp (LinearMap.proj lam) (AlgEquiv.toLinearMap (split n))
    let τ := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
    let τB : B →ₗ[K] K :=
      LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
        (TensorProduct.map (τ r) (τ s))
    let primitive := fun (n : Nat) (lam : Nat.Partition n) =>
      (AlgEquiv.symm (split n)) (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
    let labels := Nat.Partition r × Nat.Partition s
    let primitiveB := fun μ : labels =>
      TensorProduct.tmul K (primitive r μ.1) (primitive s μ.2)
    let blockB := fun μ : labels =>
      LinearMap.comp
        (TensorProduct.lift (Matrix.kroneckerBilinear (R := K) (α := K)))
        (TensorProduct.map (block r μ.1) (block s μ.2))
    let sH := fun lam : Nat.Partition m => (τ m (primitive m lam))⁻¹
    let sB := fun μ : labels => (τB (primitiveB μ))⁻¹
    let multiplicity := fun (lam : Nat.Partition m) (μ : labels) =>
      Module.finrank K
        (LinearMap.range (Matrix.toLin' (block m lam (inclusion (primitiveB μ)))))
    ∀ (c : Subalgebra.center K B) (lam : Nat.Partition m),
      let cScalar := fun μ : labels =>
        let t := (row r μ.1, row s μ.2)
        blockB μ c.val t t
      let norm := Finset.sum D (fun d => Tw d * inclusion c.val * Tw (d⁻¹))
      block m lam norm =
        (sH lam * Finset.sum Finset.univ (fun μ : labels =>
          (multiplicity lam μ : K) * cScalar μ / sB μ)) •
          (1 : Matrix (Tableau m lam) (Tableau m lam) K)
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 q.ne_zero) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
  := @RelativeNormCharacterFormula
#print axioms WorkspaceExact_RelativeNormCharacterFormula

theorem WorkspaceExact_FirstColumnSignRestriction :
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      ∀ (shape : YoungDiagram) (hsize : shape.card = m),
        let V := TauCeti.StandardYoungTableau shape → K
        let ρ := TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
          (fun d hd _ => regular d hd)
        let prefixIndices : Set (Fin (shape.card - 1)) :=
          {i | Fin.val i + 1 < r}
        let signScalar : K := -((q⁻¹ : Units K) : K)
        let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
          (TauCeti.permCoxeterSystem shape.card) prefixIndices signScalar
        let p := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
          (fun w => ((q⁻¹ : Units K) : K) ^ (2 * (TauCeti.permCoxeterSystem r).length w))
        let signPart : Submodule K V := LinearMap.range (ρ (p⁻¹ • a))
        (shape.colLen 0 < r → signPart = ⊥) ∧
        (shape.colLen 0 = r →
          ∃ (ν : YoungDiagram) (hν : ν.card = m - r),
            (∀ row : Nat, ν.rowLen row = shape.rowLen row - 1) ∧
            let U := TauCeti.StandardYoungTableau ν → K
            let σ := TauCeti.TypeAHeckeAlgebra.seminormalRep q ν
              (fun d hd _ => regular d hd)
            ∃ f : U ≃ₗ[K] signPart,
              let includeSign : U → V := fun u => (f u : V)
              (∀ (i : Fin (shape.card - 1)) (_ : i ∈ prefixIndices) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q i) (includeSign u) =
                  signScalar • includeSign u) ∧
              (∀ (j : Fin (ν.card - 1)) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q
                  (⟨r + Fin.val j, by
                    have hj := j.isLt
                    omega⟩ : Fin (shape.card - 1))) (includeSign u) =
                  includeSign (σ (TauCeti.TypeAHeckeAlgebra.T q j) u)))
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 q.ne_zero) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
  := @FirstColumnSignRestriction
#print axioms WorkspaceExact_FirstColumnSignRestriction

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

theorem WorkspaceExact_SignSchurNormalization :
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N) (s : Nat),
    let r := N + 1
    let m := r + s
    let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
    let B := TensorProduct K (H r) (H s)
    let inclusion : B →ₐ[K] H m :=
      Algebra.TensorProduct.lift
        (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
    let Tableau := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)
    let row := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
    let split := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
        (fun d hd _ => regular d hd)
    let block := fun (n : Nat) (lam : Nat.Partition n) =>
      LinearMap.comp (LinearMap.proj lam) (AlgEquiv.toLinearMap (split n))
    let trace := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
    let traceB : B →ₗ[K] K :=
      LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
        (TensorProduct.map (trace r) (trace s))
    let primitive := fun (n : Nat) (lam : Nat.Partition n) =>
      (AlgEquiv.symm (split n)) (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
    let primitiveB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
      TensorProduct.tmul K (primitive r alpha) (primitive s nu)
    let schur := fun (n : Nat) (lam : Nat.Partition n) => (trace n (primitive n lam))⁻¹
    let schurB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
      (traceB (primitiveB alpha nu))⁻¹
    let epsilon := TauCeti.Nat.Partition.ones r
    let zSign : H r :=
      (AlgEquiv.symm (split r)) (Pi.single epsilon (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K))
    let signScalar : K := -((q⁻¹ : Units K) : K)
    let csR := TauCeti.permCoxeterSystem r
    let aR : H r := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
      (fun w => signScalar ^ CoxeterSystem.length csR w • TauCeti.TypeAHeckeAlgebra.Tw q csR w)
    let pR : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
      (fun w => ((q⁻¹ : Units K) : K) ^ (2 * CoxeterSystem.length csR w))
    let cs := TauCeti.permCoxeterSystem m
    let prefixIndices : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs prefixIndices signScalar
    let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
    letI : DecidablePred minimum := Classical.decPred minimum
    let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
    let Tw : Equiv.Perm (Fin m) → H m := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let Z := Finset.sum D (fun d => Tw d * a * Tw (d⁻¹))
    let multiplicity := fun (lam : Nat.Partition m) (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
      Module.finrank K
        (LinearMap.range (Matrix.toLin' (block m lam (inclusion (primitiveB alpha nu)))))
    (∀ i : Fin (r - 1),
      block r epsilon (TauCeti.TypeAHeckeAlgebra.T q i) =
        signScalar • (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K)) ∧
    aR = pR • zSign ∧
    pR = schur r epsilon ∧
    (∀ (alpha : Nat.Partition r) (nu : Nat.Partition s),
      schurB alpha nu = schur r alpha * schur s nu) ∧
    (∀ lam : Nat.Partition m,
      block m lam Z =
        (schur m lam * Finset.sum Finset.univ (fun nu : Nat.Partition s =>
          (multiplicity lam epsilon nu : K) / schur s nu)) •
          (1 : Matrix (Tableau m lam) (Tableau m lam) K))
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
  := @SignSchurNormalization
#print axioms WorkspaceExact_SignSchurNormalization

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

theorem WorkspaceExact_MinimalKernelSpectrum :
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let cs := TauCeti.permCoxeterSystem m
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : K) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      let hQP : IsUnit QP := by
        apply isUnit_iff_ne_zero.mpr
        dsimp only [QP]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
        simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
          regular (j + 1) (Nat.succ_pos j)
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H m := (↑((IsUnit.unit hQP)⁻¹) : K) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
            TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units (H m) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H m := e * (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let schur := fun (n : Nat) (lam : Nat.Partition n) =>
        let split := TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
          (fun d hd _ => regular d hd)
        let t := TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
        let primitive := (AlgEquiv.symm split) (Pi.single lam (Matrix.single t t (1 : K)))
        (TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
          primitive)⁻¹
      ∀ lam : Nat.Partition m,
        let shape := YoungDiagram.ofPartition lam
        let V := TauCeti.StandardYoungTableau shape → K
        let cast : H m ≃ₐ[K] H shape.card :=
          AlgEquiv.cast (A := H) (Eq.symm (YoungDiagram.card_ofPartition lam))
        let ρ : H m →ₐ[K] Module.End K V :=
          AlgHom.comp (TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
            (fun d hd _ => regular d hd)) (AlgEquiv.toAlgHom cast)
        let corner : Submodule K V := LinearMap.range (ρ e)
        corner ≠ ⊥ →
          shape.colLen 0 ≤ r ∧
          (shape.colLen 0 < r → ∀ v : ↥corner, ρ X (v : V) = 0) ∧
          (shape.colLen 0 = r →
            ∃ nu : Nat.Partition (m - r),
              (∀ row : Nat, (YoungDiagram.ofPartition nu).rowLen row = shape.rowLen row - 1) ∧
              let scalar := schur m lam / (beta * schur (m - r) nu)
              scalar ≠ 0 ∧ ∀ v : ↥corner, ρ X (v : V) = scalar • (v : V))
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
  := @MinimalKernelSpectrum
#print axioms WorkspaceExact_MinimalKernelSpectrum

theorem WorkspaceExact_MinimalKernelGeneration :
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    let V := LinearMap.range (π e)
    show A →+* Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).mp (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π e (Subtype.val v) = Subtype.val v
        obtain ⟨w, hw⟩ := (LinearMap.mem_range.mp (Subtype.property v))
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let cs := TauCeti.permCoxeterSystem m
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : K) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      let hQP : IsUnit QP := by
        apply isUnit_iff_ne_zero.mpr
        dsimp only [QP]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
        simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
          regular (j + 1) (Nat.succ_pos j)
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H m := (↑((IsUnit.unit hQP)⁻¹) : K) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
            TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units (H m) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let he : IsIdempotentElem e := by
        obtain ⟨he, _⟩ :=
          (ParabolicSymmetrizer K q N (Nat.le_trans hN (Nat.le_succ N)) k hk hQP).2.2
        exact he
      let A := IsIdempotentElem.Corner he
      let middle : H m := (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m)
      let X : A := ⟨e * middle * e, ⟨middle, rfl⟩⟩
      let U := PiTensorProduct K (fun _ : Fin m => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin m → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin m → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin m → Fin N) K ≃ₗ[K] Finsupp (Fin m → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H m →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m))
      let ρ := cornerAction K (H m) U π e he
      TwoSidedIdeal.span ({X} : Set A) = TwoSidedIdeal.ker ρ
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
  := @MinimalKernelGeneration
#print axioms WorkspaceExact_MinimalKernelGeneration

theorem WorkspaceExact_FullKernelGeneration :
let cornerAlgebra := fun (K H : Type) [Field K] [Ring H] [Algebra K H]
    (e : H) (he : IsIdempotentElem e) =>
  let A := IsIdempotentElem.Corner he
  show Algebra K A from by
    let scalar (c : K) : A := ⟨c • e, (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩
    let scalars : K →+* A :=
      { toFun := scalar
        map_zero' := Subtype.ext (zero_smul K e)
        map_one' := Subtype.ext (one_smul K e)
        map_add' := fun c d => Subtype.ext (add_smul c d e)
        map_mul' := fun c d => Subtype.ext (show (c * d) • e = (c • e) * (d • e) from by
          rw [smul_mul_assoc, mul_smul_comm, he.eq, smul_smul]) }
    exact RingHom.toAlgebra' scalars (fun c x => Subtype.ext (by
      change (c • e) * Subtype.val x = Subtype.val x * (c • e)
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).1 (Subtype.property x)
      rw [smul_mul_assoc, mul_smul_comm, hl, hr]))
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    letI : Algebra K A := cornerAlgebra K H e he
    let V := LinearMap.range (π e)
    show A →ₐ[K] Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).1 (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      have fixed (v : ↥V) : π e (Subtype.val v) = Subtype.val v := by
        obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Subtype.property v)
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul, commutes' := ?scalar }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        exact Subtype.ext (fixed v)
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
      case scalar =>
        intro c
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (c • e) (Subtype.val v) = c • Subtype.val v
        rw [_root_.map_smul, LinearMap.smul_apply, fixed]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
  let m := fun {s : Nat} (k : Fin s → Nat) => Finset.sum Finset.univ k
  let qInteger := fun j : Nat =>
    Finset.sum (Finset.range j) (fun a => ((q : K) ^ 2) ^ a)
  let QP := fun {s : Nat} (k : Fin s → Nat) =>
    Finset.prod Finset.univ (fun i : Fin s =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
  let quantumUnit (s : Nat) (k : Fin s → Nat) : IsUnit (QP k) := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [QP]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
    simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
      regular (j + 1) (Nat.succ_pos j)
  let e := fun {s : Nat} (k : Fin s → Nat) =>
    let cs := TauCeti.permCoxeterSystem (m k)
    let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
    let P := TauCeti.fiberSubgroup (fun x : Fin (m k) => (coordinates x).1)
    letI : Fintype ↥P := Fintype.ofFinite ↥P
    (↑((IsUnit.unit (quantumUnit s k))⁻¹) : K) •
      Finset.sum Finset.univ (fun p : ↥P =>
        (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
          TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
  let idempotent (s : Nat) (hs : 2 ≤ s) (k : Fin s → Nat) (hk : ∀ i : Fin s, 0 < k i) :
      IsIdempotentElem (e k) := by
    cases s with
    | zero => exact (Nat.not_succ_le_zero 1 hs).elim
    | succ u =>
      obtain ⟨he, _⟩ := (_root_.ParabolicSymmetrizer K q u hs k hk (quantumUnit (u + 1) k)).2.2
      exact he
  let blockInclusion := fun (a b : Nat) (x : H a) (y : H b) =>
    (TauCeti.TypeAHeckeAlgebra.stageEquiv K q (a + b)).symm
      (TauCeti.InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q a x)
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q b y)))
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (n : Nat) (hn : N < n) (k : Fin n → Nat) (hk : ∀ i : Fin n, 0 < k i),
      Antitone k →
      let d := n - r
      let split : r + d = n := Nat.add_sub_of_le hn
      let blocks := fun i : Fin (r + d) => k (Fin.cast split i)
      let initialBlocks := fun i : Fin r => blocks (Fin.castAdd d i)
      let suffix := fun i : Fin d => blocks (Fin.natAdd r i)
      let strandSplit : m initialBlocks + m suffix = m k := by
        have hcount := Fin.sum_univ_add blocks
        have hcast := Fintype.sum_equiv (Fin.castOrderIso split).toEquiv blocks k (fun _ => rfl)
        exact Eq.trans hcount.symm hcast
      let cs := TauCeti.permCoxeterSystem (m initialBlocks)
      let prefixIndices : Set (Fin (m initialBlocks - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H (m initialBlocks) := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) initialBlocks
      let word : List (Fin (m initialBlocks - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m initialBlocks - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m initialBlocks - 1)))) (List.finRange r)
      let Gamma : Units (H (m initialBlocks)) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H (m initialBlocks) :=
        e initialBlocks * (↑Gamma : H (m initialBlocks)) * a * (↑(Gamma⁻¹) : H (m initialBlocks)) * e initialBlocks
      let included : H (m k) := AlgEquiv.cast (R := K) (A := H) strandSplit
        (blockInclusion (m initialBlocks) (m suffix) X (e suffix))
      let he := idempotent n (Nat.le_trans hN (Nat.le_of_lt hn)) k hk
      let A := IsIdempotentElem.Corner he
      letI : Algebra K A := cornerAlgebra K (H (m k)) (e k) he
      let U := PiTensorProduct K (fun _ : Fin (m k) => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin (m k) → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin (m k) => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin (m k) → Fin N) K ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H (m k) →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m k))
      let ρ := cornerAction K (H (m k)) U π (e k) he
      ∃ Xn : A,
        Subtype.val Xn = included ∧
        let J := TwoSidedIdeal.span ({Xn} : Set A)
        TwoSidedIdeal.ker ρ = J ∧
        ∃ f : (TwoSidedIdeal.ringCon J).Quotient ≃ₐ[K] AlgHom.range ρ,
          ∀ x : A, Subtype.val (f (RingCon.mkₐ K (TwoSidedIdeal.ringCon J) x)) = ρ x
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
  := @FullKernelGeneration
#print axioms WorkspaceExact_FullKernelGeneration

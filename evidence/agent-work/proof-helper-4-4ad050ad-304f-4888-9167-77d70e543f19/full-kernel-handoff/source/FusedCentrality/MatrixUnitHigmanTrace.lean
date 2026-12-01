import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.SplitSymmetricTraceWeights

set_option maxHeartbeats 2000000

open scoped BigOperators

namespace MatrixUnitHigmanTraceSupport

-- The next two proofs are from Alphabeta-Math's MatrixCasimir.lean,
-- revision 57d0eb69533933e299c54552bf14d57d31483d4b (Apache-2.0).
-- Their compiled declarations were checked at the kernel workspace pins.
-- Keep their proof bodies here so this module needs only configured imports.

/-- The full matrix-unit Casimir acts by the ordinary matrix trace.
The scalar s is the Schur normalization of the dual matrix units. -/
private theorem matrixUnitCasimir {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (s : R) :
    (∑ i : ι, ∑ j : ι,
      Matrix.single i j 1 * M * Matrix.single j i s) =
      (s * Matrix.trace M) • (1 : Matrix ι ι R) := by
  simp_rw [Matrix.single_mul_mul_single, one_mul]
  ext a b
  by_cases hab : a = b
  · subst b
    simp [Matrix.single, Matrix.trace, Finset.mul_sum, mul_comm, smul_eq_mul]
  · have hz (x : ι) : ¬ (x = a ∧ x = b) := by
      rintro ⟨ha, hb⟩
      exact hab (ha.symm.trans hb)
    simp [Matrix.single, hab, hz, smul_eq_mul]

/-- The standard matrix units and s-scaled transposed matrix units have
trace pairing s times the Kronecker pairing. -/
private theorem traceMatrixUnits {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (i j k l : ι) (s : R) :
    Matrix.trace (Matrix.single i j (1 : R) * Matrix.single k l s) =
      if i = l ∧ j = k then s else 0 := by
  rw [Matrix.trace_single_mul]
  simp [Matrix.single, and_comm, eq_comm]


private theorem expandDual {K A I : Type*} [Field K] [Ring A] [Algebra K A]
    [Fintype I] (τ : A →ₗ[K] K) (u : Module.Basis I K A) (v : I → A)
    (diag : ∀ i, τ (u i * v i) = 1)
    (off : ∀ i j, i ≠ j → τ (u i * v j) = 0) (a : A) :
    (∑ i, τ (a * v i) • u i) = a := by
  classical
  have coeff (j : I) : τ (a * v j) = u.repr a j := by
    let pairing : A →ₗ[K] K := τ.comp (LinearMap.mulRight K (v j))
    change pairing a = _
    calc
      pairing a = pairing (∑ i, u.repr a i • u i) :=
        congrArg pairing (u.sum_repr a).symm
      _ = ∑ i, u.repr a i * τ (u i * v j) := by
        simp only [map_sum, map_smul, smul_eq_mul, pairing,
          LinearMap.comp_apply, LinearMap.mulRight_apply]
      _ = u.repr a j := by
        rw [Finset.sum_eq_single j]
        · rw [diag, mul_one]
        · intro i _ hij
          rw [off i j hij, mul_zero]
        · simp
  simpa only [coeff] using u.sum_repr a

private theorem compareDual {K A I J : Type*} [Field K] [Ring A] [Algebra K A]
    [Fintype I] [Fintype J] (τ : A →ₗ[K] K)
    (symm : ∀ a b : A, τ (a * b) = τ (b * a))
    (x y : Module.Basis I K A)
    (diag : ∀ i, τ (x i * y i) = 1)
    (off : ∀ i j, i ≠ j → τ (x i * y j) = 0)
    (u : Module.Basis J K A) (v : J → A)
    (diag' : ∀ j, τ (u j * v j) = 1)
    (off' : ∀ i j, i ≠ j → τ (u i * v j) = 0) (b : A) :
    (∑ i, x i * b * y i) = ∑ j, u j * b * v j := by
  -- Lemma 7.1, basis independence. Use the two coordinate resolutions
  -- of the inverse pairing in place of forming its tensor explicitly.
  have expandY (j : J) : (∑ i, τ (x i * v j) • y i) = v j := by
    have diagY (i : I) : τ (y i * x i) = 1 := (symm _ _).trans (diag i)
    have offY (i k : I) (h : i ≠ k) : τ (y i * x k) = 0 :=
      (symm _ _).trans (off k i h.symm)
    simpa only [symm (v j)] using expandDual τ y x diagY offY (v j)
  calc
    (∑ i, x i * b * y i) =
        ∑ i, ∑ j, τ (x i * v j) • (u j * b * y i) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        x i * b * y i = (∑ j, τ (x i * v j) • u j) * b * y i :=
          congrArg (fun a => a * b * y i) (expandDual τ u v diag' off' (x i)).symm
        _ = _ := by simp only [Finset.sum_mul, Algebra.smul_mul_assoc]
    _ = ∑ j, ∑ i, τ (x i * v j) • (u j * b * y i) := Finset.sum_comm
    _ = ∑ j, u j * b * v j := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        (∑ i, τ (x i * v j) • (u j * b * y i)) =
            (u j * b) * (∑ i, τ (x i * v j) • y i) := by
          simp only [Finset.mul_sum, Algebra.mul_smul_comm]
        _ = _ := by rw [expandY]

end MatrixUnitHigmanTraceSupport

theorem MatrixUnitHigmanTrace : (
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
) :=
(by
  classical
  intro K _ A _ _ _ Λ _ d _ _ _ split τ s hsymm _ hweight ι _ x y hdiag hoff b
  dsimp only
  constructor
  · intro κ _ x' y' hdiag' hoff'
    exact MatrixUnitHigmanTraceSupport.compareDual τ hsymm x y hdiag hoff x' y' hdiag' hoff' b
  · -- Lemma 7.1, matrix-unit duality. The reviewed endpoint supplies the
    -- unit-valued Schur weights and their trace formula. The preceding
    -- SplitSymmetricTraceWeights result constructs weights when needed.
    let standard (ℓ : Λ) := Matrix.stdBasis K (d ℓ) (d ℓ)
    let X : Module.Basis (Σ ℓ, d ℓ × d ℓ) K A :=
      (Pi.basis standard).map split.symm.toLinearEquiv
    let Y (p : Σ ℓ, d ℓ × d ℓ) : A :=
      split.symm (Pi.single p.1 (Matrix.single p.2.2 p.2.1 (s p.1 : K)))
    -- Pi.basis and Matrix.stdBasis_eq_single identify the lifted basis vectors.
    have splitX (p : Σ ℓ, d ℓ × d ℓ) :
        split (X p) = Pi.single p.1 (Matrix.single p.2.1 p.2.2 (1 : K)) := by
      rcases p with ⟨ℓ, i, j⟩
      simp only [X, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
        AlgEquiv.apply_symm_apply, Pi.basis_apply, standard, Matrix.stdBasis_eq_single]
    have splitY (p : Σ ℓ, d ℓ × d ℓ) :
        split (Y p) = Pi.single p.1 (Matrix.single p.2.2 p.2.1 (s p.1 : K)) :=
      split.apply_symm_apply _
    have tracePair (p q : Σ ℓ, d ℓ × d ℓ) :
        τ (X p * Y q) = if p = q then 1 else 0 := by
      rcases p with ⟨ℓ, i, j⟩
      rcases q with ⟨m, k, n⟩
      rw [hweight, map_mul, splitX, splitY]
      simp only [Pi.mul_apply]
      rw [Finset.sum_eq_single ℓ]
      · by_cases h : m = ℓ
        · subst m
          simp only [Pi.single_eq_same, MatrixUnitHigmanTraceSupport.traceMatrixUnits, Sigma.mk.inj_iff,
            heq_eq_eq, Prod.mk.injEq, true_and, mul_ite, mul_zero, inv_mul_cancel₀ (s ℓ).ne_zero]
        · have hpq : (⟨ℓ, (i, j)⟩ : Σ ℓ, d ℓ × d ℓ) ≠ ⟨m, (k, n)⟩ :=
            fun e => h (congrArg Sigma.fst e).symm
          simp [Pi.single_eq_of_ne (Ne.symm h), hpq]
      · intro a _ ha
        simp [Pi.single_eq_of_ne ha]
      · simp
    -- Pairing with the full basis X suffices to use Y as its dual family.
    have matrixSum :
        (∑ i, x i * b * y i) = ∑ p, X p * b * Y p := by
      apply MatrixUnitHigmanTraceSupport.compareDual τ hsymm x y hdiag hoff X Y
      · intro p
        simp [tracePair]
      · intro p q hpq
        simp [tracePair, hpq]
    -- Lemma 7.1, block evaluation. Project the sum and keep the terms
    -- supported in the selected block before using the one-block calculation.
    intro ℓ
    rw [matrixSum]
    simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, splitX, splitY]
    rw [Fintype.sum_sigma, Finset.sum_eq_single ℓ]
    · simp only [Pi.single_eq_same, Fintype.sum_prod_type]
      exact MatrixUnitHigmanTraceSupport.matrixUnitCasimir (split b ℓ) (s ℓ : K)
    · intro m _ hm
      simp [Pi.single_eq_of_ne hm.symm]
    · simp)

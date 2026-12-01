import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.FirstColumnSignRestriction
import FusedCentrality.SignSchurNormalization
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.SplitSymmetricTraceWeights
import FusedCentrality.ParabolicSymmetrizer
namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

abbrev Regular := ∀ d : ℕ, 0 < d → additiveContent ((q : K)^2) (d : Int) ≠ 0
abbrev H (n : ℕ) := TypeAHeckeAlgebra K q n
abbrev W (n : ℕ) := Equiv.Perm (Fin n)
abbrev sgn : K := -(↑q⁻¹ : K)
abbrev prefix (n r : ℕ) : Set (Fin (n - 1)) := {i | i.val + 1 < r}
abbrev a (n r : ℕ) : H q n :=
  parabolicEigenSum (permCoxeterSystem n) (prefix n r) (sgn q)
abbrev p (r : ℕ) : K :=
  ∑ w : W r, (↑q⁻¹ : K) ^ (2 * (permCoxeterSystem r).length w)
abbrev rep (reg : Regular q) (μ : YoungDiagram) :=
  seminormalRep q μ (fun d hd _ => reg d hd)
abbrev Tableau (n : ℕ) (λ : Nat.Partition n) :=
  StandardYoungTableau (YoungDiagram.ofPartition λ)
abbrev row (n : ℕ) (λ : Nat.Partition n) : Tableau n λ :=
  StandardYoungTableau.rowSuperstandard _
abbrev split (reg : Regular q) (n : ℕ) :=
  seminormalPiEquiv (n := n) (q := q) (fun d hd _ => reg d hd)
abbrev primitive (reg : Regular q) (n : ℕ) (λ : Nat.Partition n) : H q n :=
  (split q reg n).symm (Pi.single λ (Matrix.single (row n λ) (row n λ) (1 : K)))
abbrev schur (reg : Regular q) (n : ℕ) (λ : Nat.Partition n) : K :=
  (canonicalTrace (q := q) (permCoxeterSystem n) (primitive q reg n λ))⁻¹
abbrev rho (reg : Regular q) (n : ℕ) (λ : Nat.Partition n) :
    H q n →ₐ[K] Module.End K (Tableau n λ → K) :=
  (rep q reg (YoungDiagram.ofPartition λ)).comp
    (AlgEquiv.cast (A := H q) (YoungDiagram.card_ofPartition λ).symm).toAlgHom

open private castAdd_sign_sum schur_ne_zero from FusedCentrality.SignSchurNormalization
open private normalizer_ne_zero column_basis_sign prefix_weight_sum from FusedCentrality.FirstColumnSignRestriction
open private block_parabolic block_monotone block_poincare from FusedCentrality.ParabolicSymmetrizer

private theorem matrix_rho (reg : Regular q) (n : ℕ) (λ : Nat.Partition n) (x : H q n) :
    Matrix.toLin' (split q reg n x λ) = rho q reg n λ x := by
  rw [seminormalPiEquiv_apply]
  apply Matrix.toLin'_toMatrix'

private theorem comp_generators {n : ℕ} {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module K U] [Module K V]
    (σ : H q n →ₐ[K] Module.End K U) (τ : H q n →ₐ[K] Module.End K V)
    (f : U →ₗ[K] V)
    (h : ∀ i u, τ (T q i) (f u) = f (σ (T q i) u))
    (x : H q n) (u : U) : τ x (f u) = f (σ x u) := by
  have hx : x ∈ Algebra.adjoin K (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    exact Subalgebra.mem_top
  revert u
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | algebraMap c => intro u; simp
  | add y z _ _ hy hz => intro u; simp [hy, hz]
  | mul y z _ _ hy hz =>
    intro u
    simp only [map_mul, Module.End.mul_apply, hz, hy]

private theorem range_rank_one {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (Matrix.single t t (1 : K)))) = 1 := by
  suffices hrange : LinearMap.range (Matrix.toLin' (Matrix.single t t (1 : K))) =
      K ∙ (Pi.single t (1 : K)) by
    rw [hrange]
    apply finrank_span_singleton
    intro h
    have := congrFun h t
    simpa using this
  have heval (v : ι → K) :
      Matrix.toLin' (Matrix.single t t (1 : K)) v = v t • Pi.single t 1 := by
    rw [Matrix.toLin'_apply]
    ext i
    by_cases hi : i = t
    · subst i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single t]
      · simp
      · intro j _ hj
        simp [Matrix.single_apply, hj]
      · simp
    · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hi, Pi.single_eq_of_ne hi]
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    rw [heval]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨Pi.single t c, by rw [heval]; simp⟩

private theorem rank_on_range {V U : Type} [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U] (P A : Module.End K V) (B : Module.End K U)
    (f : U ≃ₗ[K] LinearMap.range P)
    (hf : ∀ u, A (f u : V) = (f (B u) : V)) :
    Module.finrank K (LinearMap.range (A * P)) = Module.finrank K (LinearMap.range B) := by
  let F : U →ₗ[K] V := (LinearMap.range P).subtype.comp f.toLinearMap
  have hF : Function.Injective F := Subtype.val_injective.comp f.injective
  have hRange : LinearMap.range (A * P) = (LinearMap.range B).map F := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      let u := f.symm ⟨P w, ⟨w, rfl⟩⟩
      have hu : (f u : V) = P w := congrArg Subtype.val (f.apply_symm_apply _)
      exact ⟨B u, ⟨u, rfl⟩, by change (f (B u) : V) = A (P w); rw [← hf, hu]⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨w, hw⟩ := (f u).property
      exact ⟨w, by change A (P w) = (f (B u) : V); rw [hw, hf]⟩
  rw [hRange]
  exact (Submodule.equivMapOfInjective F hF _).finrank_eq.symm

end
end MinimalSpectrum

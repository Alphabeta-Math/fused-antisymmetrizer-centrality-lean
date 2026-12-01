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

set_option maxHeartbeats 2000000
namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

abbrev Regular := ∀ d : ℕ, 0 < d → additiveContent ((q : K)^2) (d : Int) ≠ 0
abbrev H (n : ℕ) := TypeAHeckeAlgebra K q n
abbrev W (n : ℕ) := Equiv.Perm (Fin n)
abbrev sgn : K := -(↑q⁻¹ : K)
abbrev prefixSet (n r : ℕ) : Set (Fin (n - 1)) := {i | i.val + 1 < r}
abbrev a (n r : ℕ) : H q n :=
  parabolicEigenSum (permCoxeterSystem n) (prefixSet n r) (sgn q)
abbrev p (r : ℕ) : K :=
  ∑ w : W r, (↑q⁻¹ : K) ^ (2 * (permCoxeterSystem r).length w)
abbrev rep (reg : Regular q) (μ : YoungDiagram) :=
  seminormalRep q μ (fun d hd _ => reg d hd)
abbrev Tableau (n : ℕ) (lam : Nat.Partition n) :=
  StandardYoungTableau (YoungDiagram.ofPartition lam)
abbrev row (n : ℕ) (lam : Nat.Partition n) : Tableau n lam :=
  StandardYoungTableau.rowSuperstandard _
abbrev split (reg : Regular q) (n : ℕ) :=
  seminormalPiEquiv (n := n) (q := q) (fun d hd _ => reg d hd)
abbrev primitive (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) : H q n :=
  (split q reg n).symm (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
abbrev schur (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) : K :=
  (canonicalTrace (q := q) (permCoxeterSystem n) (primitive q reg n lam))⁻¹
abbrev rho (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) :
    H q n →ₐ[K] Module.End K (Tableau n lam → K) :=
  (rep q reg (YoungDiagram.ofPartition lam)).comp
    (AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition lam).symm).toAlgHom


private theorem matrix_rho (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) (x : H q n) :
    Matrix.toLin' (split q reg n x lam) = rho q reg n lam x := by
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
    trivial
  revert u
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | algebraMap c => intro u; simp
  | add y z _ _ hy hz => intro u; simp [hy, hz]
  | mul y z _ _ hy hz =>
    intro u
    simp only [map_mul, mul_apply_eq_comp, hz, hy]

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
        simp [Matrix.single_apply, Ne.symm hj]
      · simp
    · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Ne.symm hi]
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
namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)
open private castAdd_sign_sum schur_ne_zero from FusedCentrality.SignSchurNormalization
open private normalizer_ne_zero from FusedCentrality.FirstColumnSignRestriction

abbrev epsilon (r : ℕ) := TauCeti.Nat.Partition.ones r
abbrev aR (r : ℕ) : H q r :=
  ∑ w : W r, sgn q ^ (permCoxeterSystem r).length w • Tw q (permCoxeterSystem r) w
abbrev zSign (reg : Regular q) (r : ℕ) : H q r :=
  (split q reg r).symm (Pi.single (epsilon r) 1)
abbrev signEnd (reg : Regular q) (mu : YoungDiagram) (r : ℕ) :=
  rep q reg mu ((p q r)⁻¹ • a q mu.card r)
abbrev test (reg : Regular q) (r s : ℕ) (nu : Nat.Partition s) : H q (r+s) :=
  castAdd K q r s (primitive q reg r (epsilon r)) * natAdd K q r s (primitive q reg s nu)
abbrev rankTest (reg : Regular q) (r s : ℕ) (lam : Nat.Partition (r+s)) (nu : Nat.Partition s) :=
  Module.finrank K (LinearMap.range (rho q reg (r+s) lam (test q reg r s nu)))
abbrev Z (r s : ℕ) : H q (r+s) :=
  let cs := permCoxeterSystem (r+s)
  let minimum := cs.IsMinimalCosetRep (blockParabolicSet r s)
  letI := Classical.decPred minimum
  Finset.sum (Finset.univ.filter minimum)
    (fun d => Tw q cs d * a q (r+s) r * Tw q cs d⁻¹)

-- Section 7.2, Eq. (12). The primitive sign test is the central sign
-- idempotent because the column tableau set has exactly one element.
private theorem castAdd_primitive_sign (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) :
    castAdd K q r s (primitive q reg r (epsilon r)) =
      (p q r)⁻¹ • a q (r+s) r := by
  classical
  letI : Subsingleton (Tableau r (epsilon r)) :=
    StandardYoungTableau.subsingleton_of_rowLen_le_one
      (YoungDiagram.rowLen_ofPartition_ones_le_one r 0)
  have hmat : Matrix.single (row r (epsilon r)) (row r (epsilon r)) (1 : K) = 1 := by
    ext i j
    have h₁ : i = row r (epsilon r) := Subsingleton.elim _ _
    have h₂ : j = row r (epsilon r) := Subsingleton.elim _ _
    rw [h₁, h₂]
    simp
  have heq : primitive q reg r (epsilon r) = zSign q reg r := by
    unfold primitive zSign
    rw [hmat]
  have hCast : castAdd K q r s (aR q r) = a q (r+s) r :=
    castAdd_sign_sum q r s
  rw [hSign, map_smul] at hCast
  rw [heq, ← hCast, smul_smul, inv_mul_cancel₀ (normalizer_ne_zero q reg r), one_smul]

private theorem cast_a {n n' : ℕ} (h : n = n') (r : ℕ) :
    AlgEquiv.cast (R := K) (A := H q) h (a q n r) = a q n' r := by
  subst n'
  rfl

private theorem prefix_test_end (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) (lam : Nat.Partition (r+s)) :
    rho q reg (r+s) lam (castAdd K q r s (primitive q reg r (epsilon r))) =
      signEnd q reg (YoungDiagram.ofPartition lam) r := by
  rw [castAdd_primitive_sign q reg r s hSign]
  change rep q reg _ ((AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition lam).symm)
    ((p q r)⁻¹ • a q (r+s) r)) = _
  rw [map_smul, cast_a]
  rfl

-- For the cut with zero trailing strands, the same intertwining proof uses
-- algebraMap and never asks for a nonexistent tail generator.
private theorem spectator_intertwines (reg : Regular q) (r s : ℕ)
    (lam : Nat.Partition (r+s)) (nu : Nat.Partition s)
    (F : (Tableau s nu → K) →ₗ[K] (Tableau (r+s) lam → K))
    (hf : ∀ (j : Fin ((YoungDiagram.ofPartition nu).card - 1)) u,
      rep q reg (YoungDiagram.ofPartition lam)
        (T q ⟨r + j.val, by
          have hj := j.isLt
          have := YoungDiagram.card_ofPartition nu
          have := YoungDiagram.card_ofPartition lam
          omega⟩) (F u) = F (rep q reg (YoungDiagram.ofPartition nu) (T q j) u))
    (x : H q s) (u : Tableau s nu → K) :
    rho q reg (r+s) lam (natAdd K q r s x) (F u) = F (rho q reg s nu x u) := by
  apply comp_generators q (rho q reg s nu) ((rho q reg (r+s) lam).comp (natAdd K q r s)) F
  intro i v
  change rep q reg _ ((AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition lam).symm)
    (natAdd K q r s (T q i))) (F v) =
    F (rep q reg _ ((AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition nu).symm)
      (T q i)) v)
  rw [natAdd_T, cast_T, cast_T]
  exact hf _ v

-- Proposition 7.4 invokes Lemma 7.3 on exactly the primitive tests used by
-- SignSchurNormalization. Move the tail factor to the left to act on the
-- image of the prefix projector, then transport its rank through f.
private theorem rankTest_eq (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) (lam : Nat.Partition (r+s))
    (nu0 : Nat.Partition s)
    (f : (Tableau s nu0 → K) ≃ₗ[K] LinearMap.range
      (signEnd q reg (YoungDiagram.ofPartition lam) r))
    (hf : ∀ (j : Fin ((YoungDiagram.ofPartition nu0).card - 1)) u,
      rep q reg (YoungDiagram.ofPartition lam)
        (T q ⟨r + j.val, by
          have hj := j.isLt
          have := YoungDiagram.card_ofPartition nu0
          have := YoungDiagram.card_ofPartition lam
          omega⟩) (f u : Tableau (r+s) lam → K) =
        (f (rep q reg (YoungDiagram.ofPartition nu0) (T q j) u) : Tableau (r+s) lam → K))
    (nu : Nat.Partition s) :
    rankTest q reg r s lam nu = if nu = nu0 then 1 else 0 := by
  classical
  let F := (LinearMap.range (signEnd q reg (YoungDiagram.ofPartition lam) r)).subtype.comp
    f.toLinearMap
  let x := primitive q reg s nu
  let y := primitive q reg r (epsilon r)
  have hcomm := commute_castAdd_natAdd (R := K) (q := q) (a := r) (b := s) y x
  change Module.finrank K (LinearMap.range (rho q reg (r+s) lam
    (castAdd K q r s y * natAdd K q r s x))) = _
  rw [hcomm.eq, map_mul, prefix_test_end q reg r s hSign]
  rw [rank_on_range (signEnd q reg (YoungDiagram.ofPartition lam) r)
    (rho q reg (r+s) lam (natAdd K q r s x)) (rho q reg s nu0 x) f
    (spectator_intertwines q reg r s lam nu0 F hf x)]
  rw [← matrix_rho q reg s nu0]
  change Module.finrank K (LinearMap.range (Matrix.toLin' ((split q reg s)
      ((split q reg s).symm (Pi.single nu (Matrix.single (row s nu) (row s nu) (1 : K)))) nu0))) = _
  rw [AlgEquiv.apply_symm_apply]
  by_cases h : nu = nu0
  · subst nu
    simp only [Pi.single_eq_same, if_pos rfl]
    exact range_rank_one (row s nu0)
  · rw [Pi.single_eq_of_ne h.symm, if_neg h, map_zero, LinearMap.range_zero, finrank_bot]

private theorem rankTest_eq_zero (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) (lam : Nat.Partition (r+s))
    (h : LinearMap.range (signEnd q reg (YoungDiagram.ofPartition lam) r) = ⊥)
    (nu : Nat.Partition s) : rankTest q reg r s lam nu = 0 := by
  have hz : signEnd q reg (YoungDiagram.ofPartition lam) r = 0 :=
    LinearMap.range_eq_bot.mp h
  let x := primitive q reg s nu
  let y := primitive q reg r (epsilon r)
  have hcomm := commute_castAdd_natAdd (R := K) (q := q) (a := r) (b := s) y x
  change Module.finrank K (LinearMap.range (rho q reg (r+s) lam
    (castAdd K q r s y * natAdd K q r s x))) = _
  rw [hcomm.eq, map_mul, prefix_test_end q reg r s hSign, hz, mul_zero,
    LinearMap.range_zero, finrank_bot]

private theorem compressed_scalar {A V : Type} [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] (rho' : A →ₐ[K] Module.End K V) {e z x : A}
    (he : IsIdempotentElem e) {beta c : K} (hb : beta ≠ 0)
    (hc : e * z * e = beta • x) (hz : rho' z = c • 1)
    (v : LinearMap.range (rho' e)) :
    rho' x (v : V) = (c / beta) • (v : V) := by
  have hfix : rho' e (v : V) = (v : V) := by
    obtain ⟨w, hw⟩ := v.property
    rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
  have hce := congrArg (fun x' : A => rho' x' (v : V)) hc
  simp only [map_mul, mul_apply_eq_comp, map_smul, LinearMap.smul_apply, hz, hfix,
    one_apply_eq_self] at hce
  rw [map_smul] at hce
  have hce' := congrArg (fun w : V => beta⁻¹ • w) hce
  simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul, div_eq_mul_inv, mul_comm c] using hce'.symm

end
end MinimalSpectrum

import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.SurvivingParabolicIntersection
import FusedCentrality.InverseReplacementAfterSandwich
import FusedCentrality.ParabolicSymmetrizer

set_option maxHeartbeats 2000000

theorem SurvivingNormSummand : (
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
) :=
(by
  classical
  intro R _ q N r hr k hk m qInteger QP hQP H W cs length Tw coordinates first P e I a
    gamma hFirst hAfter Gamma X part J K u hu hMin d summand factored
  -- Alphabeta Math, "Full quantum relative-norm proof", steps 2 and 4,
  -- and manuscript §5, Proposition 5.1, display following the intersection.
  -- The intersection declaration supplies an existential shuffle. Transport
  -- its length conclusion to the input gamma by checked shuffle uniqueness.
  obtain ⟨g, hgFirst, hgMono, _, _, hgLength⟩ :=
    SurvivingParabolicIntersection N hr k hk
  have hrm : r ≤ m := calc
    r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, k i := Finset.sum_le_sum fun i _ => hk i
    _ = m := rfl
  let A (j : Fin 2) := Finset.univ.filter (fun x : Fin m => part x = j)
  have memFirst {x : Fin m} (hx : x.val < r) : x ∈ A 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hx⟩
  have memAfter {x : Fin m} (hx : r ≤ x.val) : x ∈ A 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right (Nat.not_lt.mpr hx)⟩
  -- Use the same local transport as InverseReplacementAfterSandwich. Its
  -- helper is private. The supplementary shuffle API is indexed by r + l,
  -- so use r ≤ m to supply l and transport both shuffles together.
  have shuffleEq {b n : Nat} (hbn : b ≤ n) (v w : Equiv.Perm (Fin n))
      (hAgree : ∀ x : Fin n, x.val < b → v x = w x)
      (hwBefore : StrictMonoOn w {x : Fin n | x.val < b})
      (hvAfter : StrictMonoOn v {x : Fin n | b ≤ x.val})
      (hwAfter : StrictMonoOn w {x : Fin n | b ≤ x.val}) : v = w := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hbn
    have before : StrictMono (fun i : Fin b => w (Fin.castAdd l i)) :=
      fun i j hij => hwBefore i.isLt j.isLt hij
    have after (z : Equiv.Perm (Fin (b + l)))
        (hz : StrictMonoOn z {x : Fin (b + l) | b ≤ x.val}) :
        StrictMono (fun j : Fin l => z (Fin.natAdd b j)) :=
      fun i j hij => hz (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left hij b)
    have hvBefore : StrictMono (fun i : Fin b => v (Fin.castAdd l i)) := by
      intro i j hij
      change v (Fin.castAdd l i) < v (Fin.castAdd l j)
      rw [hAgree (Fin.castAdd l i) i.isLt, hAgree (Fin.castAdd l j) j.isLt]
      exact before hij
    apply TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet
      (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨hvBefore, after v hvAfter⟩)
      (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨before, after w hwAfter⟩)
    intro y
    constructor
    · intro hy
      have h := hAgree (v.symm y) hy
      rw [v.apply_symm_apply] at h
      rwa [h, w.symm_apply_apply]
    · intro hy
      have h := hAgree (w.symm y) hy
      rw [w.apply_symm_apply] at h
      rwa [← h, v.symm_apply_apply]
  have hGamma : gamma = g :=
    shuffleEq hrm gamma g (fun x hx => (hFirst x hx).trans (hgFirst x hx).symm)
      (fun _ hx _ hy hxy => hgMono 0 (memFirst hx) (memFirst hy) hxy)
      hAfter (fun _ hx _ hy hxy => hgMono 1 (memAfter hx) (memAfter hy) hxy)
  -- Rewriting K along hGamma transports the same right-coset minimum.
  have hLength : length (u * gamma) = length u + length gamma := by
    rw [hGamma]
    exact hgLength u hu (fun v hv => hMin v (by simpa only [K, hGamma] using hv))
  have hReverse : cs.length (gamma⁻¹ * u⁻¹) = cs.length gamma⁻¹ + cs.length u⁻¹ := by
    rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv]
    exact (show cs.length (u * gamma) = cs.length u + cs.length gamma from hLength).trans
      (Nat.add_comm _ _)
  -- Step 4: the native type-A length-additive product is at TauCeti
  -- b2350004c40546f72a9ed4f47921b94b9517174e. On the right, the
  -- positive lift is indexed by the inverse permutation, with factors
  -- reversed and lengths preserved by inversion.
  have hTw : Tw (u * gamma) = Tw u * Tw gamma :=
    (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) (cs := cs) hLength).symm
  have hTwInv : Tw ((u * gamma)⁻¹) = Tw (gamma⁻¹) * Tw (u⁻¹) := by
    rw [mul_inv_rev]
    exact (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) (cs := cs) hReverse).symm
  have huInv : u⁻¹ ∈ P := P.inv_mem hu
  obtain ⟨_, hAction, _⟩ := ParabolicSymmetrizer R q N hr k hk hQP
  have hLeft : e * Tw u = (q : R) ^ length u • e := (hAction u hu).2
  have hRight : Tw (u⁻¹) * e = (q : R) ^ length u • e := by
    have h := (hAction u⁻¹ huInv).1
    change Tw (u⁻¹) * e = (q : R) ^ cs.length (u⁻¹) • e at h
    rwa [cs.length_inv] at h
  -- Step 3, identity (I), is applied inside the sandwich through the
  -- registered Lemma 4.2. The algebra inverse occurs in the definition of X.
  have hX : X = e * Tw gamma * a * Tw (gamma⁻¹) * e :=
    (InverseReplacementAfterSandwich R q N hr k hk hQP gamma hFirst hAfter).2
  -- The normalization wording in Crampé–Poulain d'Andecy (arXiv:2001.11372v1,
  -- proof of Proposition 9.5(1)) calls a one-dimensional ideal generator an
  -- idempotent. At q = 1 in ℂ[S₂], (1 - s)² = 2(1 - s), so its idempotent
  -- is (1 - s)/2. The calculation here uses the two eigenactions of the
  -- manuscript's explicitly normalized e. Source: https://arxiv.org/abs/2001.11372v1
  constructor
  · change e * Tw (u * gamma) * a * Tw ((u * gamma)⁻¹) * e =
      e * Tw u * Tw gamma * a * Tw (gamma⁻¹) * Tw (u⁻¹) * e
    rw [hTw, hTwInv]
    simp only [mul_assoc]
  · calc
      factored = (e * Tw u) * ((Tw gamma * a * Tw (gamma⁻¹)) * (Tw (u⁻¹) * e)) := by
        change e * Tw u * Tw gamma * a * Tw (gamma⁻¹) * Tw (u⁻¹) * e = _
        simp only [mul_assoc]
      _ = (q : R) ^ (2 * length u) • X := by
        rw [hLeft, hRight, hX]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, two_mul, mul_assoc])

#print axioms SurvivingNormSummand

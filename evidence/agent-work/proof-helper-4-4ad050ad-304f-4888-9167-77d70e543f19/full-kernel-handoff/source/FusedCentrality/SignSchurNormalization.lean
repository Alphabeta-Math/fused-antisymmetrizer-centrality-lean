import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.RelativeNormCharacterFormula
import FusedCentrality.ParabolicAntisymmetrizer
import FusedCentrality.SplitSymmetricTraceWeights

set_option maxHeartbeats 2000000

namespace SignSchurNormalizationProof

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.YoungTableau
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

private abbrev Regular :=
  ∀ d : Nat, 0 < d → additiveContent ((q : K) ^ 2) (d : Int) ≠ 0

private abbrev H (n : Nat) := TypeAHeckeAlgebra K q n
private abbrev W (n : Nat) := Equiv.Perm (Fin n)
private abbrev Tableau (n : Nat) (lam : Nat.Partition n) :=
  StandardYoungTableau (YoungDiagram.ofPartition lam)
private abbrev row (n : Nat) (lam : Nat.Partition n) : Tableau n lam :=
  StandardYoungTableau.rowSuperstandard _
private abbrev split (reg : Regular q) (n : Nat) :=
  seminormalPiEquiv (n := n) (q := q) (fun d hd _ => reg d hd)
private abbrev eps (n : Nat) := TauCeti.Nat.Partition.ones n
private abbrev sign : K := -(↑q⁻¹ : K)
private abbrev zSign (reg : Regular q) (n : Nat) : H q n :=
  (split q reg n).symm (Pi.single (eps n) 1)
private abbrev aR (n : Nat) : H q n :=
  ∑ w : W n, sign q ^ (permCoxeterSystem n).length w • Tw q (permCoxeterSystem n) w
private abbrev pR (n : Nat) : K :=
  ∑ w : W n, (↑q⁻¹ : K) ^ (2 * (permCoxeterSystem n).length w)
private abbrev trace (n : Nat) := canonicalTrace (q := q) (permCoxeterSystem n)
private abbrev primitive (reg : Regular q) (n : Nat) (lam : Nat.Partition n) : H q n :=
  (split q reg n).symm (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
private abbrev schur (reg : Regular q) (n : Nat) (lam : Nat.Partition n) : K :=
  (trace q n (primitive q reg n lam))⁻¹
private abbrev prefixSet (n r : Nat) : Set (Fin (n - 1)) := {i | (i : Nat) + 1 < r}

private theorem columnSubsingleton (n : Nat) : Subsingleton (Tableau n (eps n)) :=
  StandardYoungTableau.subsingleton_of_rowLen_le_one
    (YoungDiagram.rowLen_ofPartition_ones_le_one n 0)

-- In the all-ones diagram, every cell lies in column zero. The checked
-- axial-distance criterion therefore supplies the column case of each
-- seminormal generator, in the actual block of the split equivalence.
private theorem sign_generator (reg : Regular q) (n : Nat) (i : Fin (n - 1)) :
    split q reg n (T q i) (eps n) = sign q • (1 : Matrix (Tableau n (eps n)) _ K) := by
  classical
  let μ := YoungDiagram.ofPartition (eps n)
  let u := row n (eps n)
  let j : Fin (μ.card - 1) := Fin.cast (by rw [YoungDiagram.card_ofPartition]) i
  have col (k : Fin μ.card) : colIndex u.toTableau k = 0 := by
    have h := (u.toTableau.symm k).property
    change ((u.toTableau.symm k).val.1, (u.toTableau.symm k).val.2) ∈ μ at h
    have hlt := (YoungDiagram.mem_iff_lt_rowLen.mp h)
    change (u.toTableau.symm k).val.2 < μ.rowLen (u.toTableau.symm k).val.1 at hlt
    have hle := YoungDiagram.rowLen_ofPartition_ones_le_one n (u.toTableau.symm k).val.1
    change (u.toTableau.symm k).val.2 = 0
    change μ.rowLen _ ≤ 1 at hle
    omega
  have hj : j.val + 1 < μ.card := by
    have h : j.val < μ.card - 1 := j.isLt
    omega
  have hdist : axialDistance u.toTableau j.val hj = -1 :=
    (u.axialDistance_eq_neg_one_iff j.val _).mpr ((col _).trans (col _).symm)
  rw [seminormalPiEquiv_apply, cast_T]
  let := columnSubsingleton n
  ext v w
  have hv : v = u := Subsingleton.elim _ _
  have hw : w = u := Subsingleton.elim _ _
  subst v
  subst w
  change LinearMap.toMatrixAlgEquiv' (seminormalRep q μ _ (T q j)) u u = _
  rw [LinearMap.toMatrixAlgEquiv'_apply,
    seminormalRep_T_single_of_abs_eq_one j u (by rw [hdist]; decide), hdist,
    seminormalDiag_neg_one (pow_ne_zero _ q.ne_zero)]
  simp [sign]

-- §7.2. Apply the registered parabolic antisymmetrizer to unit-size blocks
-- to obtain the left eigenrelation on the full prefix. Its factorial
-- hypothesis is satisfied since every block contributes the factor [1] = 1.
private theorem fullEigenSum_left (N : Nat) (hN : 2 ≤ N) (i : Fin (N + 1 - 1)) :
    T q i * aR q (N + 1) = sign q • aR q (N + 1) := by
  classical
  let r := N + 1
  have registered {n : Nat} (k : Fin r → Nat) (hk : ∀ i, 0 < k i)
      (hn : n = ∑ i, k i)
      (hQP : IsUnit (∏ i : Fin r, ∏ j ∈ Finset.range (k i),
        ∑ a ∈ Finset.range (j + 1), ((q : K)^2)^a)) :
      ∀ i ∈ prefixSet n r,
        T q i * parabolicEigenSum (permCoxeterSystem n) (prefixSet n r) (sign q) =
          sign q • parabolicEigenSum (permCoxeterSystem n) (prefixSet n r) (sign q) := by
    subst n
    intro j hj
    exact ((ParabolicAntisymmetrizer K q N (by omega) k hk hQP).1 j hj).1
  have h := registered (n := r) (fun _ => 1) (fun _ => Nat.zero_lt_one)
    (by simp) (by simp) i (by
      change i.val + 1 < r
      have hi : i.val < r - 1 := i.isLt
      omega)
  have hprefix : prefixSet r r = Set.univ := by
    ext j
    change j.val + 1 < r ↔ True
    have hj := Nat.succ_lt_succ j.isLt
    change j.val + 1 < r - 1 + 1 at hj
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at hj
    exact iff_true_intro hj
  let cs := permCoxeterSystem r
  let := Fintype.ofFinite (cs.parabolic Set.univ)
  rw [hprefix, parabolicEigenSum_eq_sum (cs := cs) (J := Set.univ),
    cs.sum_parabolic_univ (fun w => sign q ^ cs.length w • Tw q cs w)] at h
  exact h

-- The column block is one dimensional, so its scalar evaluation is an
-- algebra homomorphism. In §7.2 we can propagate the left eigenrelation from
-- the generators to this character and apply it to the central idempotent.
-- This proves vanishing on every other block without a tableau witness there.
private def signCharacter (reg : Regular q) (n : Nat) : H q n →ₐ[K] K := by
  let u := row n (eps n)
  let eval : Matrix (Tableau n (eps n)) (Tableau n (eps n)) K →ₐ[K] K :=
    { toFun := fun M => M u u
      map_zero' := rfl
      map_one' := Matrix.one_apply_eq u
      map_add' := fun _ _ => rfl
      map_mul' := by
        intro M L
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · intro v _ hv
          exact (hv ((columnSubsingleton n).allEq v u)).elim
        · simp
      commutes' := by
        intro k
        simp [Algebra.algebraMap_eq_smul_one] }
  exact eval.comp ((Pi.evalAlgHom K _ (eps n)).comp (split q reg n).toAlgHom)

private theorem signCharacter_apply (reg : Regular q) (n : Nat) (x : H q n) :
    signCharacter q reg n x = split q reg n x (eps n) (row n (eps n)) (row n (eps n)) :=
  rfl

private theorem signCharacter_T (reg : Regular q) (n : Nat) (i : Fin (n - 1)) :
    signCharacter q reg n (T q i) = sign q := by
  rw [signCharacter_apply, sign_generator]
  simp

private theorem sign_sum_value (reg : Regular q) (n : Nat) :
    signCharacter q reg n (aR q n) = pR q n := by
  classical
  let cs := permCoxeterSystem n
  -- Alphabeta Math reduced-word independence, step 1.1. Evaluate each
  -- positive lift using its reduced word at the fixed sign scalar.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hlist (u : List (Fin (n - 1))) :
      (List.map (signCharacter q reg n) (u.map (T q))).prod = sign q ^ u.length := by
    induction u with
    | nil => simp
    | cons i u ih => simp only [List.map_cons, List.prod_cons, List.length_cons,
        signCharacter_T, ih, pow_succ']
  have hword (w : W n) : signCharacter q reg n (Tw q cs w) = sign q ^ cs.length w := by
    obtain ⟨u, hu, rfl⟩ := cs.exists_isReduced w
    rw [Tw_wordProd cs hu, map_list_prod, hlist, hu.eq]
  change signCharacter q reg n (∑ w : W n, sign q ^ cs.length w • Tw q cs w) =
    ∑ w : W n, (↑q⁻¹ : K) ^ (2 * cs.length w)
  simp only [map_sum, map_smul, hword, smul_eq_mul, ← pow_add, ← two_mul,
    pow_mul, sign, neg_sq]

private theorem sign_sum_eq (reg : Regular q) (N : Nat) (hN : 2 ≤ N) :
    aR q (N + 1) = pR q (N + 1) • zSign q reg (N + 1) := by
  classical
  let n := N + 1
  let a := aR q n
  let z := zSign q reg n
  let e := split q reg n
  let χ := signCharacter q reg n
  have hgen (x : H q n) : x * a = χ x • a := by
    have hx : x ∈ Algebra.adjoin K (Set.range (T (n := n) q)) := by
      rw [adjoin_range_T]
      trivial
    induction hx using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [signCharacter_T]
      exact fullEigenSum_left q N hN i
    | algebraMap k => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Algebra.algebraMap_self_apply]
    | add _ _ _ _ hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | mul _ _ _ _ hx hy => rw [mul_assoc, hy, mul_smul_comm, hx, smul_smul, map_mul, mul_comm]
  have he : e z = Pi.single (eps n) 1 := e.apply_symm_apply _
  have hz : χ z = 1 := by
    change signCharacter q reg n z = 1
    rw [signCharacter_apply]
    change (e z) (eps n) (row n (eps n)) (row n (eps n)) = 1
    rw [he, Pi.single_eq_same]
    exact Matrix.one_apply_eq _
  have ha : z * a = a := by rw [hgen, hz, one_smul]
  change a = pR q n • z
  apply e.injective
  funext lam
  by_cases h : lam = eps n
  · subst lam
    have hval := sign_sum_value q reg n
    rw [signCharacter_apply] at hval
    simpa only [map_smul, Pi.smul_apply, he, Pi.single_eq_same] using
      (show e a (eps n) = pR q n • (1 : Matrix (Tableau n (eps n)) _ K) from by
        let := columnSubsingleton n
        ext u v
        have hu : u = row n (eps n) := Subsingleton.elim _ _
        have hv : v = row n (eps n) := Subsingleton.elim _ _
        subst u
        subst v
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact hval)
  · have hzero : e a lam = 0 := by
      have eq := congrFun (congrArg e ha) lam
      simpa only [map_mul, Pi.mul_apply, he, Pi.single_eq_of_ne h, zero_mul] using eq.symm
    simp only [hzero, map_smul, Pi.smul_apply, he, Pi.single_eq_of_ne h, smul_zero]

private theorem trace_sign_sum (n : Nat) : trace q n (aR q n) = 1 := by
  classical
  simp only [aR, map_sum, map_smul, canonicalTrace_Tw]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

private theorem primitive_sign (reg : Regular q) (n : Nat) :
    primitive q reg n (eps n) = zSign q reg n := by
  classical
  let := columnSubsingleton n
  have h : Matrix.single (row n (eps n)) (row n (eps n)) (1 : K) = 1 := by
    ext u v
    have hu : u = row n (eps n) := Subsingleton.elim _ _
    have hv : v = row n (eps n) := Subsingleton.elim _ _
    subst u
    subst v
    simp
  unfold primitive zSign
  rw [h]

private theorem sign_schur (reg : Regular q) (N : Nat) (hN : 2 ≤ N) :
    pR q (N + 1) = schur q reg (N + 1) (eps (N + 1)) := by
  have h := trace_sign_sum q (N + 1)
  rw [sign_sum_eq q reg N hN, map_smul, smul_eq_mul] at h
  unfold schur
  rw [primitive_sign]
  exact eq_inv_of_mul_eq_one_left h


-- Alphabeta Math parabolic freeness step 2.1 identifies the included
-- parabolic basis. Here the prefix subgroup is the range of the Coxeter
-- restriction map. Its preservation of length gives reducedness in the
-- ambient system, and castAdd_T identifies each included generator.
-- https://alphabetamath.cc/item/thm-hh-parabolic-hecke-freeness-and-induced-bases
private theorem castAdd_sign_sum (r s : Nat) :
    castAdd K q r s (aR q r) =
      parabolicEigenSum (permCoxeterSystem (r + s)) (prefixSet (r + s) r) (sign q) := by
  classical
  let cs := permCoxeterSystem r
  let ct := permCoxeterSystem (r + s)
  let I := prefixSet (r + s) r
  let f : Fin (r - 1) → Fin (r + s - 1) := Fin.castLE (by omega)
  have hf : ∀ i j, CoxeterMatrix.A (r - 1) i j = CoxeterMatrix.A (r + s - 1) (f i) (f j) := by
    intro i j
    simp only [coxeterMatrixA_apply, Fin.ext_iff, f, Fin.val_castLE]
  have hset : Set.range f = I := by
    ext i
    change (∃ j, f j = i) ↔ i.val + 1 < r
    constructor
    · rintro ⟨j, rfl⟩
      have hj := j.isLt
      change j.val + 1 < r
      omega
    · intro hi
      exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
  let g := cs.parabolicHom ct hf
  have hg : g.range = ct.parabolic I := by
    rw [← hset]
    exact cs.range_parabolicHom hf
  let e : W r ≃ ct.parabolic I :=
    Equiv.ofBijective (fun w => ⟨g w, hg ▸ ⟨w, rfl⟩⟩)
      ⟨fun _ _ h => cs.parabolicHom_injective hf (congrArg Subtype.val h),
        fun w => by
          have hw : (w : W (r + s)) ∈ g.range := hg.symm ▸ w.property
          obtain ⟨x, hx⟩ := hw
          exact ⟨x, Subtype.ext hx⟩⟩
  have hlift (w : W r) : castAdd K q r s (Tw q cs w) = Tw q ct (g w) := by
    obtain ⟨u, hu, rfl⟩ := cs.exists_isReduced w
    have hword := cs.parabolicHom_wordProd (cs' := ct) hf u
    have hv : ct.IsReduced (u.map f) := by
      rw [CoxeterSystem.IsReduced, ← hword, cs.length_parabolicHom hf, hu.eq, List.length_map]
    rw [show g (cs.wordProd u) = ct.wordProd (u.map f) from hword, Tw_wordProd _ hu,
      Tw_wordProd _ hv, map_list_prod]
    simp only [List.map_map, Function.comp_def, castAdd_T]
    rfl
  let := Fintype.ofFinite (ct.parabolic I)
  rw [parabolicEigenSum_eq_sum (cs := ct) (J := I)]
  change castAdd K q r s (∑ w : W r, sign q ^ cs.length w • Tw q cs w) = _
  simp only [map_sum, map_smul, hlift]
  refine Fintype.sum_equiv e _ _ fun w => ?_
  change sign q ^ cs.length w • Tw q ct (g w) =
    sign q ^ ct.length (g w) • Tw q ct (g w)
  rw [show ct.length (g w) = cs.length w from cs.length_parabolicHom hf w]

private abbrev B (r s : Nat) := H q r ⊗[K] H q s
private abbrev inclusion (r s : Nat) : B q r s →ₐ[K] H q (r + s) :=
  Algebra.TensorProduct.lift (castAdd K q r s) (natAdd K q r s) commute_castAdd_natAdd
private abbrev traceB (r s : Nat) : B q r s →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map (trace q r) (trace q s))
private abbrev primitiveB (reg : Regular q) {r s : Nat} (alpha : Nat.Partition r) (nu : Nat.Partition s) :=
  primitive q reg r alpha ⊗ₜ[K] primitive q reg s nu
private abbrev schurB (reg : Regular q) {r s : Nat} (alpha : Nat.Partition r) (nu : Nat.Partition s) :=
  (traceB q r s (primitiveB q reg alpha nu))⁻¹

private theorem schurB_product (reg : Regular q) {r s : Nat}
    (alpha : Nat.Partition r) (nu : Nat.Partition s) :
    schurB q reg alpha nu = schur q reg r alpha * schur q reg s nu := by
  simp [schurB, traceB, primitiveB, schur, smul_eq_mul, mul_comm]

private theorem schur_ne_zero (reg : Regular q) (n : Nat) (lam : Nat.Partition n) :
    schur q reg n lam ≠ 0 := by
  classical
  let _ : FiniteDimensional K (H q n) :=
    Module.Finite.of_basis (basisTw q (permCoxeterSystem n))
  let _ : ∀ p : Nat.Partition n, Nonempty (Tableau n p) := fun p => ⟨row n p⟩
  let cs := permCoxeterSystem n
  obtain ⟨weights, hw⟩ := SplitSymmetricTraceWeights (split q reg n) (trace q n)
    (canonicalTrace_mul_comm cs)
    (fun x hx => (forall_canonicalTrace_mul_eq_zero_iff cs x).mp hx)
  have hp : trace q n (primitive q reg n lam) = (↑(weights lam) : K)⁻¹ := by
    rw [hw, primitive, AlgEquiv.apply_symm_apply, Finset.sum_eq_single lam]
    · rw [Pi.single_eq_same, Matrix.trace_single_eq_same, mul_one]
    · intro p _ hp
      rw [Pi.single_eq_of_ne hp, Matrix.trace_zero, mul_zero]
    · simp
  unfold schur
  rw [hp, inv_inv]
  exact (weights lam).ne_zero


private abbrev block (reg : Regular q) (n : Nat) (lam : Nat.Partition n) :=
  (LinearMap.proj lam).comp (split q reg n).toLinearMap
private abbrev blockB (reg : Regular q) {r s : Nat} (alpha : Nat.Partition r) (nu : Nat.Partition s) :=
  (TensorProduct.lift (Matrix.kroneckerBilinear (R := K) (α := K))).comp
    (TensorProduct.map (block q reg r alpha) (block q reg s nu))
private abbrev coefficient (reg : Regular q) {r s : Nat}
    (c : B q r s) (alpha : Nat.Partition r) (nu : Nat.Partition s) : K :=
  let t := (row r alpha, row s nu)
  blockB q reg alpha nu c t t
private abbrev multiplicity (reg : Regular q) {r s : Nat} (lam : Nat.Partition (r + s))
    (alpha : Nat.Partition r) (nu : Nat.Partition s) :=
  Module.finrank K (LinearMap.range (Matrix.toLin'
    (block q reg (r + s) lam (inclusion q r s (primitiveB q reg alpha nu)))))
private abbrev minima (r s : Nat) :=
  let pred := CoxeterSystem.IsMinimalCosetRep (permCoxeterSystem (r + s)) (blockParabolicSet r s)
  letI : DecidablePred pred := Classical.decPred pred
  Finset.filter pred (Finset.univ : Finset (W (r + s)))
private abbrev norm (r s : Nat) (a : H q (r + s)) : H q (r + s) :=
  ∑ d ∈ minima r s, Tw q (permCoxeterSystem (r + s)) d * a *
    Tw q (permCoxeterSystem (r + s)) d⁻¹

private theorem tensor_sign_central (reg : Regular q) (N : Nat) (hN : 2 ≤ N) (s : Nat) :
    aR q (N + 1) ⊗ₜ[K] (1 : H q s) ∈ Subalgebra.center K (B q (N + 1) s) := by
  classical
  let r := N + 1
  let e := split q reg r
  let z := zSign q reg r
  have hz (x : H q r) : Commute x z := by
    change x * z = z * x
    apply e.injective
    funext lam
    have he : e z = Pi.single (eps r) 1 := e.apply_symm_apply _
    by_cases h : lam = eps r
    · subst lam
      simp only [map_mul, Pi.mul_apply, he, Pi.single_eq_same, mul_one, one_mul]
    · simp only [map_mul, Pi.mul_apply, he, Pi.single_eq_of_ne h, mul_zero, zero_mul]
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      sign_sum_eq q reg N hN, mul_smul_comm, smul_mul_assoc, (hz x).eq]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

private theorem coefficient_sign (reg : Regular q) (N : Nat) (hN : 2 ≤ N) (s : Nat)
    (alpha : Nat.Partition (N + 1)) (nu : Nat.Partition s) :
    coefficient q reg (aR q (N + 1) ⊗ₜ[K] (1 : H q s)) alpha nu =
      if alpha = eps (N + 1) then pR q (N + 1) else 0 := by
  classical
  let r := N + 1
  have ht :
      coefficient q reg (aR q r ⊗ₜ[K] (1 : H q s)) alpha nu =
        split q reg r (aR q r) alpha (row r alpha) (row r alpha) := by
    unfold coefficient blockB
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    change _ * split q reg s (1 : H q s) nu (row s nu) (row s nu) = _
    simp only [map_one, Pi.one_apply, Matrix.one_apply_eq, mul_one]
    rfl
  change _ = (if alpha = eps r then pR q r else 0)
  rw [ht, show aR q r = pR q r • zSign q reg r from sign_sum_eq q reg N hN]
  simp only [zSign, map_smul, Pi.smul_apply, AlgEquiv.apply_symm_apply]
  by_cases h : alpha = eps r
  · subst alpha
    simp only [Pi.single_eq_same, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, ite_true]
  · simp only [Pi.single_eq_of_ne h, smul_zero, Matrix.zero_apply, ite_eq_right h]

-- §7.2 and Eq. (12). Specialize the registered Lemma 7.2 to the central
-- tensor a_r ⊗ 1. The multiplicity remains the rank of the image of a
-- primitive diagonal idempotent. The literature audit dismisses the
-- suspected spectator dimension factor precisely because that rank counts
-- one per copy. CP v1 Prop. 9.5(1), p. 43 is a wording error about an
-- unnormalized generator being idempotent: (1-s)^2 = 2(1-s) in C[S2].
-- Here the sign idempotent is zSign and aR is its scalar multiple.
private theorem endpoint (reg : Regular q) (N : Nat) (hN : 2 ≤ N) (s : Nat)
    (hnorm : ∀ (c : Subalgebra.center K (B q (N + 1) s))
      (lam : Nat.Partition (N + 1 + s)),
        block q reg (N + 1 + s) lam (norm q (N + 1) s (inclusion q (N + 1) s c.val)) =
          (schur q reg (N + 1 + s) lam * (∑ mu : Nat.Partition (N + 1) × Nat.Partition s,
            (multiplicity q reg lam mu.1 mu.2 : K) * coefficient q reg c.val mu.1 mu.2 /
              schurB q reg mu.1 mu.2)) •
            (1 : Matrix (Tableau (N + 1 + s) lam) _ K)) :
    let r := N + 1
    let m := r + s
    (∀ i : Fin (r - 1), split q reg r (T q i) (eps r) =
      sign q • (1 : Matrix (Tableau r (eps r)) _ K)) ∧
    aR q r = pR q r • zSign q reg r ∧
    pR q r = schur q reg r (eps r) ∧
    (∀ (alpha : Nat.Partition r) (nu : Nat.Partition s),
      schurB q reg alpha nu = schur q reg r alpha * schur q reg s nu) ∧
    (∀ lam : Nat.Partition m,
      block q reg m lam (norm q r s
        (parabolicEigenSum (permCoxeterSystem m) (prefixSet m r) (sign q))) =
      (schur q reg m lam * (∑ nu : Nat.Partition s,
        (multiplicity q reg lam (eps r) nu : K) / schur q reg s nu)) •
          (1 : Matrix (Tableau m lam) _ K)) := by
  classical
  intro r m
  refine ⟨sign_generator q reg r, sign_sum_eq q reg N hN, sign_schur q reg N hN,
    schurB_product q reg, ?_⟩
  intro lam
  let c : Subalgebra.center K (B q r s) :=
    ⟨aR q r ⊗ₜ[K] (1 : H q s), tensor_sign_central q reg N hN s⟩
  have hinc : inclusion q r s c.val =
      parabolicEigenSum (permCoxeterSystem m) (prefixSet m r) (sign q) := by
    change inclusion q r s (aR q r ⊗ₜ[K] (1 : H q s)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact castAdd_sign_sum q r s
  have hcoef (alpha : Nat.Partition r) (nu : Nat.Partition s) :
      coefficient q reg c.val alpha nu = if alpha = eps r then pR q r else 0 :=
    coefficient_sign q reg N hN s alpha nu
  have hsign := sign_schur q reg N hN
  change pR q r = schur q reg r (eps r) at hsign
  have hp : pR q r ≠ 0 := hsign ▸ schur_ne_zero q reg r (eps r)
  have hsum : (∑ mu : Nat.Partition r × Nat.Partition s,
      (multiplicity q reg lam mu.1 mu.2 : K) * coefficient q reg c.val mu.1 mu.2 /
        schurB q reg mu.1 mu.2) =
      ∑ nu : Nat.Partition s, (multiplicity q reg lam (eps r) nu : K) / schur q reg s nu := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (eps r)]
    · apply Finset.sum_congr rfl
      intro nu _
      simp only [hcoef]
      rw [schurB_product, ← hsign, mul_comm (pR q r)]
      exact mul_div_mul_right _ _ hp
    · intro alpha _ h
      simp only [hcoef, ite_eq_right h, mul_zero, zero_div, Finset.sum_const_zero]
    · simp
  rw [← hinc, hnorm c lam, hsum]

end
end SignSchurNormalizationProof

theorem SignSchurNormalization : (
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
) :=
(by
  -- Use both verified parameter arms of Lemma 7.2. Regularity for the
  -- seminormal block is proved in each arm, including q² = 1.
  refine ⟨?_, ?_⟩
  · intro q hq N hN s
    have reg : SignSchurNormalizationProof.Regular q := by
      intro d hd
      rcases hq with h | h
      · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
      · intro hz
        have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
          (pow_ne_zero 2 q.ne_zero) (d : Int)
        rw [hz, mul_zero, zpow_natCast] at hmul
        exact h d hd (sub_eq_zero.mp hmul.symm)
    exact SignSchurNormalizationProof.endpoint q reg N hN s
      (RelativeNormCharacterFormula.1 q hq N hN s)
  · intro N hN s
    let q : (RatFunc Complex)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    have reg : SignSchurNormalizationProof.Regular q := by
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
      omega
    exact SignSchurNormalizationProof.endpoint q reg N hN s
      (RelativeNormCharacterFormula.2 N hN s))

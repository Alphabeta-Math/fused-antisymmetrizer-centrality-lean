import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.ParabolicMinimalRepresentatives
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.ParabolicHeckeSubalgebra

set_option maxHeartbeats 2000000

namespace FusedParabolicLength

open TauCeti TauCeti.BraidGroup

private abbrev AdjacentIndices {m : ℕ} {C : Type*} (f : Fin m → C) :
    Set (Fin (m - 1)) :=
  {i | f (strand i) = f (strandSucc i)}

private theorem strand_lt {m : ℕ} (i : Fin (m - 1)) : strand i < strandSucc i :=
  Fin.lt_def.mpr (Nat.lt_succ_self _)

private theorem simple_mem_fiber {m : ℕ} {C : Type*} {f : Fin m → C}
    {i : Fin (m - 1)} (hi : i ∈ AdjacentIndices f) :
    (permCoxeterSystem m).simple i ∈ fiberSubgroup f := by
  rw [permCoxeterSystem_simple, transposition_eq_swap]
  exact swap_mem_fiberSubgroup hi

private theorem fiber_parabolic {m : ℕ} {C : Type*} [LinearOrder C]
    {f : Fin m → C} (hf : Monotone f) :
    fiberSubgroup f = (permCoxeterSystem m).parabolic (AdjacentIndices f) := by
  let cs := permCoxeterSystem m
  have hle : cs.parabolic (AdjacentIndices f) ≤ fiberSubgroup f :=
    cs.parabolic_le_iff.mpr fun _ hi => simple_mem_fiber hi
  refine le_antisymm (fun w hw => ?_) hle
  obtain ⟨⟨u, v⟩, ⟨hu, hv, hwuv⟩, _⟩ :=
    cs.existsUnique_isMinimalCosetRep_mul (AdjacentIndices f) w
  have huF : u ∈ fiberSubgroup f := by
    have h := mul_mem hw (inv_mem (hle hv))
    rwa [hwuv, mul_inv_cancel_right] at h
  have hu1 : u = 1 := by
    by_contra hne
    have huAll : u ∈ cs.parabolic Set.univ := by rw [cs.parabolic_univ]; trivial
    obtain ⟨i, _, hdesc⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one huAll hne
    apply cs.isMinimalCosetRep_iff.mp hu i _ hdesc
    have hreversed := hf (isRightDescent_permCoxeterSystem_iff.mp hdesc).le
    rw [mem_fiberSubgroup.mp huF, mem_fiberSubgroup.mp huF] at hreversed
    exact le_antisymm (hf (strand_lt i).le) hreversed
  simpa only [hwuv, hu1, one_mul] using hv

private theorem lt_of_adjacent {m : ℕ} {C : Type*} [PartialOrder C]
    {f : Fin m → C} (hf : Monotone f) {w : Fin m → Fin m}
    (hadj : ∀ i ∈ AdjacentIndices f, w (strand i) < w (strandSucc i))
    (x y : Fin m) (hxy : x < y) (hcolor : f x = f y) : w x < w y := by
  have hx : x.val < y.val := hxy
  have hy := y.isLt
  let t : Fin (m - 1) := ⟨x.val, by omega⟩
  let z := strandSucc t
  have hz : z.val = x.val + 1 := rfl
  have htx : strand t = x := Fin.ext rfl
  have hxz : x ≤ z := show x.val ≤ z.val by omega
  have hzy : z ≤ y := show z.val ≤ y.val by omega
  have hfxz := le_antisymm (hf hxz) ((hf hzy).trans_eq hcolor.symm)
  have ht : t ∈ AdjacentIndices f := by
    change f (strand t) = f z
    rw [htx]
    exact hfxz
  have hlt : w x < w z := htx ▸ hadj t ht
  rcases eq_or_lt_of_le hzy with he | hlt'
  · exact hlt.trans_eq (congrArg w he)
  · exact hlt.trans (lt_of_adjacent hf hadj z y hlt' (hfxz.symm.trans hcolor))
termination_by y.val - x.val
decreasing_by
  change y.val - (x.val + 1) < y.val - x.val
  omega

private theorem lt_of_not_rightDescent {m : ℕ} {w : Equiv.Perm (Fin m)}
    {i : Fin (m - 1)} (h : ¬ (permCoxeterSystem m).IsRightDescent w i) :
    w (strand i) < w (strandSucc i) :=
  lt_of_le_of_ne (le_of_not_gt (h ∘ isRightDescent_permCoxeterSystem_iff.mpr))
    (w.injective.ne (strand_lt i).ne)

private abbrev cutPart {m : ℕ} (r : ℕ) (x : Fin m) : Fin 2 :=
  if x.val < r then 0 else 1

private theorem cutPart_eq_iff {m r : ℕ} {x y : Fin m} :
    cutPart r x = cutPart r y ↔ (x.val < r ↔ y.val < r) := by
  by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp [cutPart, hx, hy]

private theorem cutPart_mono {m : ℕ} (r : ℕ) : Monotone (cutPart (m := m) r) := by
  intro x y h
  change x.val ≤ y.val at h
  unfold cutPart
  split_ifs <;> (first | decide | omega)

private theorem cut_parabolic {m r : ℕ} (hrm : r ≤ m) :
    fiberSubgroup (cutPart (m := m) r) =
      (permCoxeterSystem m).parabolic (AdjacentIndices (cutPart r)) := by
  -- Transport to the checked two-block supplier with the second size allowed to be zero.
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have hindices : AdjacentIndices (cutPart (m := r + l) r) = blockParabolicSet r l := by
    ext i
    change cutPart r (strand i) = cutPart r (strandSucc i) ↔ i ∈ blockParabolicSet r l
    rw [cutPart_eq_iff, val_strand, val_strandSucc, mem_blockParabolicSet]
    omega
  rw [hindices, permCoxeterSystem_parabolic_blockParabolicSet]
  ext w
  simp only [mem_fiberSubgroup, cutPart_eq_iff, Equiv.Perm.mem_range_finSumPermHom_iff]

private theorem block_mono {r : ℕ} (k : Fin r → ℕ) :
    Monotone (fun x => ((finSigmaFinEquiv (n := k)).symm x).1) := by
  intro x y hxy
  let e := finSigmaFinEquiv (n := k)
  change (e.symm x).1 ≤ (e.symm y).1
  by_contra! h
  have h' : e (e.symm y) < e (e.symm x) :=
    finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr (Or.inl h)
  simp only [Equiv.apply_symm_apply] at h'
  exact hxy.not_gt h'

private theorem factor_doubleCoset {m r : ℕ} {b : Fin m → Fin r} {f : Fin m → Fin 2}
    (hb : Monotone b) (hf : Monotone f) (d : Equiv.Perm (Fin m))
    (hJ : fiberSubgroup f = (permCoxeterSystem m).parabolic (AdjacentIndices f))
    (hd : ∀ x y : Fin m, x < y → f x = f y → d x < d y)
    (least : ∀ w, DoubleCoset.mk (fiberSubgroup b) (fiberSubgroup f) w =
        DoubleCoset.mk (fiberSubgroup b) (fiberSubgroup f) d →
      (permCoxeterSystem m).length d ≤ (permCoxeterSystem m).length w)
    (hK : fiberSubgroup b ⊓
        Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) (fiberSubgroup f) =
      fiberSubgroup (fun x => (b x, f (d.symm x)))) :
    let cs := permCoxeterSystem m
    let P := fiberSubgroup b
    let J := fiberSubgroup f
    let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
    let minK := fun u => ∀ v ∈ K, cs.length u ≤ cs.length (u * v)
    let minJ := fun u => ∀ v ∈ J, cs.length u ≤ cs.length (u * v)
    let dc := DoubleCoset.mk P J
    (∀ p ∈ P, cs.length (p * d) = cs.length p + cs.length d) ∧
    (∀ w, dc w = dc d → ∃ p j, p ∈ P ∧ minK p ∧ j ∈ J ∧
      w = p * d * j ∧ cs.length w = cs.length p + cs.length d + cs.length j) ∧
    ∀ w, (dc w = dc d ∧ minJ w) ↔
      ∃ p, p ∈ P ∧ minK p ∧ w = p * d ∧ cs.length w = cs.length p + cs.length d := by
  intro cs P J K minK minJ dc
  -- Manuscript §4, Eq. (9), and Xiao §7.2, steps 1–2. Use the adjacent-descent
  -- version of sorting. The inverse of the least element increases on every P block.
  -- Alphabeta Math, “Parabolic root subsystems and unique coset minima”, step 1.1
  -- gives the minimum and factorization in a standard parabolic coset. Below
  -- the Coxeter theorem is applied only after constructing the simple sets.
  have hleft : ∀ i ∈ AdjacentIndices b, ¬ cs.IsLeftDescent d i := by
    intro i hi hdesc
    exact (least _ (DoubleCoset.mk_mem_mul ⟨_, simple_mem_fiber hi⟩ d)).not_gt hdesc
  have hback : ∀ x y : Fin m, x < y → b x = b y → d.symm x < d.symm y := by
    apply lt_of_adjacent hb
    intro i hi
    have h := hleft i hi
    change ¬ (permCoxeterSystem m).IsLeftDescent d i at h
    rw [isLeftDescent_permCoxeterSystem_iff] at h
    exact lt_of_le_of_ne (le_of_not_gt h) (d.symm.injective.ne (strand_lt i).ne)
  have hlen (p) (hp : p ∈ P) : cs.length (p * d) = cs.length p + cs.length d :=
    cs.length_mul_of_forall_not_isLeftDescent ((fiber_parabolic hb).le hp) hleft
  -- Lexicographic pair colors describe the intervals of the intersection K.
  let color := fun x => toLex (b x, f (d.symm x))
  have hc : Monotone color := by
    intro x y hxy
    change toLex (b x, f (d.symm x)) ≤ toLex (b y, f (d.symm y))
    rw [Prod.Lex.toLex_le_toLex]
    rcases (hb hxy).eq_or_lt with he | hlt
    · refine Or.inr ⟨he, hf ?_⟩
      rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hback x y hlt he).le
    · exact Or.inl hlt
  have hKpar : K = cs.parabolic (AdjacentIndices color) := by
    rw [show K = _ from hK, ← fiber_parabolic hc]
    rfl
  have hminJ (u) : minJ u ↔ cs.IsMinimalCosetRep (AdjacentIndices f) u := by
    change (∀ v ∈ fiberSubgroup f, cs.length u ≤ cs.length (u * v)) ↔ _
    rw [hJ]
    rfl
  have hminK (u) : minK u ↔ cs.IsMinimalCosetRep (AdjacentIndices color) u := by
    change (∀ v ∈ K, cs.length u ≤ cs.length (u * v)) ↔ _
    rw [hKpar]
    rfl
  have hshuffle (p) (hp : p ∈ P) (hpk : minK p) : minJ (p * d) := by
    apply (hminJ _).mpr
    apply cs.isMinimalCosetRep_iff.mpr
    intro i hi
    rw [isRightDescent_permCoxeterSystem_iff]
    simp only [Equiv.Perm.mul_apply]
    have hd' := hd _ _ (strand_lt i) hi
    rcases (hb hd'.le).eq_or_lt with he | hlt
    · have hcolor : color (d (strand i)) = color (d (strandSucc i)) := by
        change toLex (b (d (strand i)), f (d.symm (d (strand i)))) =
          toLex (b (d (strandSucc i)), f (d.symm (d (strandSucc i))))
        simp only [d.symm_apply_apply, he, show f (strand i) = f (strandSucc i) from hi]
      have hlt' := lt_of_adjacent hc
        (fun t ht => lt_of_not_rightDescent (cs.isMinimalCosetRep_iff.mp ((hminK p).mp hpk) t ht))
        _ _ hd' hcolor
      exact hlt'.not_gt
    · have hlt' : b (p (d (strand i))) < b (p (d (strandSucc i))) := by
        simpa only [mem_fiberSubgroup.mp hp] using hlt
      exact fun hrev => hlt'.not_ge (hb hrev.le)
  -- Sorting the P factor modulo K supplies the ordered matching in the article.
  -- The residual K factor conjugates into J, so it can be absorbed on the right.
  have hfactor (w) (hw : dc w = dc d) :
      ∃ p j, p ∈ P ∧ minK p ∧ j ∈ J ∧
        w = p * d * j ∧ cs.length w = cs.length p + cs.length d + cs.length j := by
    obtain ⟨a, ha, v, hv, hwa⟩ := DoubleCoset.eq.mp hw.symm
    obtain ⟨⟨p, t⟩, ⟨hpk, ht, hat⟩, _⟩ :=
      cs.existsUnique_isMinimalCosetRep_mul (AdjacentIndices color) a
    have htK : t ∈ K := hKpar.symm ▸ ht
    have hp : p ∈ P := by
      have h := mul_mem ha (inv_mem (show t ∈ P from htK.1))
      rwa [hat, mul_inv_cancel_right] at h
    obtain ⟨j₀, hj₀, hj₀t⟩ := Subgroup.mem_map.mp htK.2
    have ht' : t * d = d * j₀ := by
      rw [← hj₀t, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_mul_cancel_right]
    have hw' : w = p * d * (j₀ * v) := by
      rw [hwa, hat, mul_assoc p t d, ht']
      simp only [mul_assoc]
    have hj : j₀ * v ∈ fiberSubgroup f := mul_mem hj₀ hv
    have hright := cs.length_mul_of_isMinimalCosetRep
      ((hminJ (p * d)).mp (hshuffle p hp ((hminK p).mpr hpk))) (hJ ▸ hj)
    exact ⟨p, _, hp, (hminK p).mpr hpk, hj, hw', by rw [hw', hright, hlen p hp]⟩
  refine ⟨hlen, hfactor, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨hw, hmin⟩
    obtain ⟨p, j, hp, hpk, hj, hw', hwlen⟩ := hfactor w hw
    have hcompare := hmin j⁻¹ (inv_mem hj)
    rw [hw', mul_inv_cancel_right, hlen p hp] at hcompare
    rw [hw'] at hwlen
    have hjzero : cs.length j = 0 := by omega
    have hjone : j = 1 := cs.length_eq_zero_iff.mp hjzero
    have he : w = p * d := by simpa only [hjone, mul_one] using hw'
    exact ⟨p, hp, hpk, he, he ▸ hlen p hp⟩
  · rintro ⟨p, hp, hpk, rfl, _⟩
    exact ⟨DoubleCoset.mk_mem_mul ⟨p, hp⟩ d, hshuffle p hp hpk⟩

end FusedParabolicLength

namespace FusedParabolicLength

open TauCeti TauCeti.TypeAHeckeAlgebra

private theorem basis_partition {m : ℕ} {R : Type*} [CommRing R] (q : Rˣ)
    {C : Type*} (tag : Equiv.Perm (Fin m) → C) :
    let H := TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let lift : W → H := Tw q (permCoxeterSystem m)
    let piece (i : C) := Submodule.span R (lift '' {w : W | tag w = i})
    iSupIndep piece ∧ iSup piece = ⊤ := by
  intro H W lift piece
  let line (w : W) := Submodule.span R {lift w}
  have hsplit (i : C) : piece i = ⨆ w ∈ {w : W | tag w = i}, line w := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, rfl⟩
      exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw
        (Submodule.subset_span (Set.mem_singleton _)))
    · refine iSup_le fun w => iSup_le fun hw => ?_
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨w, hw, rfl⟩)
  -- Group the independent standard basis lines by their double-coset label.
  have hind : iSupIndep line := (linearIndependent_Tw (q := q)
    (permCoxeterSystem m)).iSupIndep_span_singleton
  constructor
  · rw [iSupIndep_def]
    intro i
    have hdis : Disjoint {w : W | tag w = i} {w : W | tag w ≠ i} :=
      Set.disjoint_left.mpr fun _ hw hn => hn hw
    have hrest : (⨆ j, ⨆ (_ : j ≠ i), piece j) ≤ ⨆ w ∈ {w : W | tag w ≠ i}, line w := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      rw [hsplit j]
      refine iSup_le fun w => iSup_le fun hw => ?_
      exact le_iSup_of_le w (le_iSup_of_le (show tag w ≠ i from hw.trans_ne hj) le_rfl)
    rw [hsplit i]
    exact (hind.disjoint_biSup_biSup hdis).mono_right hrest
  · apply top_unique
    rw [← span_range_Tw (q := q) (permCoxeterSystem m)]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem (tag w) (Submodule.subset_span ⟨w, rfl, rfl⟩)

private theorem right_stable {m : ℕ} {R : Type*} [CommRing R] (q : Rˣ)
    {Q : Set (Fin (m - 1))} {S : Set (Equiv.Perm (Fin m))}
    (hS : ∀ i ∈ Q, ∀ w ∈ S, w * (permCoxeterSystem m).simple i ∈ S)
    {x b : TypeAHeckeAlgebra R q m}
    (hx : x ∈ Submodule.span R (Tw q (permCoxeterSystem m) '' S))
    (hb : b ∈ parabolic q Q) :
    x * b ∈ Submodule.span R (Tw q (permCoxeterSystem m) '' S) := by
  let cs := permCoxeterSystem m
  have hgen (i) (hi : i ∈ Q) (y : TypeAHeckeAlgebra R q m)
      (hy : y ∈ Submodule.span R (Tw q cs '' S)) :
      y * T q i ∈ Submodule.span R (Tw q cs '' S) := by
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      have htarget : Tw q cs (w * cs.simple i) ∈ Submodule.span R (Tw q cs '' S) :=
        Submodule.subset_span ⟨_, hS i hi w hw, rfl⟩
      by_cases h : cs.IsRightDescent w i
      · rw [Tw_mul_T_of_isRightDescent cs h]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)) htarget
      · rw [Tw_mul_T_of_not_isRightDescent cs h]
        exact htarget
    | zero => simp
    | add _ _ _ _ hy hz => simpa only [add_mul] using add_mem hy hz
    | smul r _ _ hy => simpa only [smul_mul_assoc] using Submodule.smul_mem _ r hy
  rw [parabolic_def] at hb
  induction hb using Algebra.adjoin_induction generalizing x with
  | mem _ hb =>
    obtain ⟨i, hi, rfl⟩ := hb
    exact hgen i hi x hx
  | algebraMap r => simpa only [Algebra.smul_def, Algebra.commutes] using Submodule.smul_mem _ r hx
  | add _ _ _ _ hb hb' => simpa only [mul_add] using add_mem (hb hx) (hb' hx)
  | mul y z _ _ hy hz => simpa only [mul_assoc] using hz (hy hx)

/-- Both parabolic actions preserve a double-coset span at every parameter. -/
theorem doubleCoset_stable {m : ℕ} {R : Type*} [CommRing R] (q : Rˣ)
    (I Q : Set (Fin (m - 1))) (d : Equiv.Perm (Fin m)) :
    let cs := permCoxeterSystem m
    let P := cs.parabolic I
    let J := cs.parabolic Q
    let S := {w | DoubleCoset.mk P J w = DoubleCoset.mk P J d}
    let H := TypeAHeckeAlgebra R q m
    let D := Submodule.span R (Tw q cs '' S)
    ∀ (x : H), x ∈ D →
      (∀ a : H, a ∈ parabolic q I → a * x ∈ D) ∧
      (∀ b : H, b ∈ parabolic q Q → x * b ∈ D) := by
  intro cs P J S H D x hx
  -- Manuscript §2 and §4 use Hecke summands. On either side, a simple
  -- generator acts by standard-basis terms whose permutations stay in the coset.
  constructor
  · intro a ha
    exact mul_mem_span_image_Tw cs
      (fun i hi w hw => (DoubleCoset.mk_mem_mul ⟨_, cs.simple_mem_parabolic hi⟩ w).trans hw)
      ha hx
  · intro b hb
    exact right_stable q
      (fun i hi w hw => (DoubleCoset.mk_mul_mem ⟨_, cs.simple_mem_parabolic hi⟩ w).trans hw)
      hx hb

end FusedParabolicLength

theorem ParabolicLengthAdditiveDecomposition : (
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
) :=
(by
  classical
  intro N r hr k hk m W cs length coords block part B A P J I Q Counts selected cell
    dc K isMinimum isFactorization
  have hrm : r ≤ m := by
    calc
      r = ∑ _i : Fin r, 1 := by simp
      _ ≤ m := Finset.sum_le_sum (fun i _ => hk i)
  have hb : Monotone block := FusedParabolicLength.block_mono k
  have hf : Monotone part := FusedParabolicLength.cutPart_mono r
  have hP : P = cs.parabolic I := FusedParabolicLength.fiber_parabolic hb
  have hJ : J = cs.parabolic Q := FusedParabolicLength.cut_parabolic hrm
  -- Manuscript Eq. (8) and Xiao §7.2, steps 1–2 supply the ordered table
  -- representatives. Use the compiled matrix endpoint for both cells and
  -- for the pair-color model of the intersection, including empty cells.
  obtain ⟨classify, hentry, hchoose⟩ := ParabolicDoubleCosetMatrices N hr k hk
  choose d hd using hchoose
  have hdlabel (α : Counts) : dc (d α) = classify.symm α := (hd α).1
  have hdclass (α : Counts) : classify (dc (d α)) = α :=
    (congrArg classify (hdlabel α)).trans (classify.apply_symm_apply α)
  have hclass (α : Counts) (w : W) :
      dc w = dc (d α) ↔ classify (dc w) = α := by
    constructor
    · intro h
      exact (congrArg classify h).trans (hdclass α)
    · intro h
      exact classify.injective (h.trans (hdclass α).symm)
  have hcounts (α : Counts) (w : W) :
      dc w = dc (d α) ↔ ∀ i : Fin r, (cell w 0 i).card = α.val i := by
    rw [hclass α w]
    have hentries (i : Fin r) : (classify (dc w)).val i = (cell w 0 i).card := by
      simpa only [eq_self, ite_true] using hentry w 0 i
    constructor
    · intro h i
      exact (hentries i).symm.trans (congrArg (fun a : Counts => a.val i) h)
    · intro h
      exact Subtype.ext (funext fun i => (hentries i).trans (h i))
  have hfactor (α : Counts) :=
    FusedParabolicLength.factor_doubleCoset hb hf (d α) hJ
      (fun x y hxy hpart => (hd α).2.1 (part x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart.symm⟩) hxy)
      (fun w hw => ((hd α).2.2.2.1 w hw).1) (hd α).2.2.2.2.1
  refine ⟨hP, hJ, d, ?_, ?_⟩
  · intro α
    exact ⟨(hd α).2.1, (hd α).2.2.1, hcounts α, (hd α).2.2.2.1,
      (hfactor α).2.1, (hfactor α).2.2⟩
  · intro R _ q qInteger QP _ H Tw HP HJ summand
    constructor
    · -- Eq. (9): apply native type-A length-additive multiplication twice
      -- to positive lifts. The generic Coxeter Hecke presentation has a
      -- different algebra type, so the older generic product is not used.
      intro α w p j h
      obtain ⟨hp, _, _, hw, hwlen⟩ := h
      have hpd : length (p * d α) = length p + length (d α) := (hfactor α).1 p hp
      have hpdj : length (p * d α * j) = length (p * d α) + length j :=
        hw ▸ (hwlen.trans (congrArg (· + length j) hpd.symm))
      calc
        Tw w = Tw (p * d α * j) := congrArg Tw hw
        _ = Tw (p * d α) * Tw j := (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw cs hpdj).symm
        _ = Tw p * Tw (d α) * Tw j := by
          rw [TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw cs hpd]
    · intro _hq
      -- Alphabeta Math, standard-basis proof step 3.1: the checked native
      -- independence and spanning statements give the two basis facts
      -- directly over R. Partition this very basis by the table labels.
      let tag : W → Counts := fun w => classify (dc w)
      let piece (α : Counts) := Submodule.span R (Tw '' {w : W | tag w = α})
      have hpiece : summand = piece := by
        funext α
        have hs : {w : W | dc w = dc (d α)} = {w : W | tag w = α} :=
          Set.ext (hclass α)
        change Submodule.span R (Tw '' {w : W | dc w = dc (d α)}) = piece α
        rw [hs]
      obtain ⟨hind, htop⟩ := FusedParabolicLength.basis_partition q tag
      refine ⟨hpiece.symm ▸ hind, hpiece.symm ▸ htop, ?_⟩
      intro α x hx
      have hs : summand α =
          Submodule.span R (Tw '' {w : W | DoubleCoset.mk (cs.parabolic I) (cs.parabolic Q) w =
            DoubleCoset.mk (cs.parabolic I) (cs.parabolic Q) (d α)}) := by
        change Submodule.span R (Tw '' {w : W | DoubleCoset.mk P J w =
          DoubleCoset.mk P J (d α)}) = _
        rw [hP, hJ]
      rw [hs] at hx ⊢
      -- This stability argument also applies at q=1 for the closed diagram.
      exact FusedParabolicLength.doubleCoset_stable q I Q (d α) x hx)

example : (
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
) := @ParabolicLengthAdditiveDecomposition

#print axioms ParabolicLengthAdditiveDecomposition
#print axioms FusedParabolicLength.doubleCoset_stable

import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.ParabolicMinimalRepresentatives
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.ParabolicHeckeSubalgebra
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
  have hleft : ∀ i ∈ AdjacentIndices b, ¬ cs.IsLeftDescent d i := by
    intro i hi hdesc
    exact (least _ (DoubleCoset.mk_mem_mul ⟨_, simple_mem_fiber hi⟩ d)).not_gt hdesc
  have hback : ∀ x y : Fin m, x < y → b x = b y → d.symm x < d.symm y := by
    apply lt_of_adjacent hb
    intro i hi
    have h := hleft i hi
    exact lt_of_not_rightDescent (fun hdesc => h (cs.isLeftDescent_inv_iff.mpr hdesc))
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

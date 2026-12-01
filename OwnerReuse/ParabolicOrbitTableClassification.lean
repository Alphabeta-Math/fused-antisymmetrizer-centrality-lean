/- Ian Xiao's existing proof, reused at the owner's explicit direction.
Original: Alphabeta-Math/kronecker-parabolic-lean/Proofs/ParabolicOrbitTableClassification.lean
Original source SHA256: 374b5245148e142b791eb2024181291602a6489897c6968bc41e992285c5b394
The imports are selected for this project; the complete declarations and proof body below are unchanged.
-/
import TauCeti.GroupTheory.Perm.FiberSubgroup
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Data.Sym.Basic
import Supplementary.PermParabolic
import OwnerReuse.ModuleTensorUniversalProperty
import Mathlib.Basic.Complex.Basic

set_option maxHeartbeats 2000000

private def parabolicCount {n : Nat} {ι : Type} [DecidableEq ι] (f : Fin n → ι) (i : ι) :
    Nat :=
  (Finset.univ.filter fun p => f p = i).card

private theorem parabolicCount_decEq {n : Nat} {ι : Type} (d e : DecidableEq ι)
    (f : Fin n → ι) (i : ι) : @parabolicCount n ι d f i = @parabolicCount n ι e f i := by
  rw [Subsingleton.elim d e]

private theorem parabolicCount_comp_iff {n : Nat} {ι : Type} [DecidableEq ι]
    (f g : Fin n → ι) :
    (∀ i, parabolicCount f i = parabolicCount g i) ↔
      ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g := by
  rw [← Sym.ofFn_eq_ofFn_iff]
  constructor
  · intro h
    apply Sym.coe_injective
    exact Multiset.ext.mpr fun i => by
      rw [Sym.count_coe_ofFn, Sym.count_coe_ofFn]
      exact h i
  · intro h i
    simpa only [parabolicCount, Sym.count_coe_ofFn] using
      congrArg (fun m : Sym ι n => Multiset.count i (m : Multiset ι)) h

private theorem parabolicCount_pair {n : Nat} {ι κ : Type}
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (f : Fin n → ι) (g : Fin n → κ) (i : ι) :
    ∑ j, parabolicCount (fun p => (f p, g p)) (i, j) = parabolicCount f i := by
  unfold parabolicCount
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
    (fun p _ => Finset.mem_univ (g p))]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext p
  simp [Prod.ext_iff]

private theorem parabolicCount_pair_right {n : Nat} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : Fin n → ι) (g : Fin n → κ) (j : κ) :
    ∑ i, parabolicCount (fun p => (f p, g p)) (i, j) = parabolicCount g j := by
  unfold parabolicCount
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun p _ => Finset.mem_univ (f p))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext p
  simp [Prod.ext_iff, and_comm]

private theorem parabolicCount_total {n : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Fin n → ι) : ∑ i, parabolicCount f i = n := by
  unfold parabolicCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem parabolicBlock_count {n m : Nat} (a : Fin m → Nat)
    (ha : ∑ i, a i = n) (i : Fin m) :
    parabolicCount (fun p => ((finSigmaFinEquiv.trans (finCongr ha)).symm p).1) i = a i := by
  let e : Fin n ≃ Σ j, Fin (a j) := (finSigmaFinEquiv.trans (finCongr ha)).symm
  change (Finset.univ.filter fun p => (e p).1 = i).card = a i
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr
    ((e.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i))).trans
      (Fintype.card_fin (a i))

private noncomputable def parabolicOrbitEquiv {G X T : Type}
    [Group G] [MulAction G X] (label : X → T) (onto : Function.Surjective label)
    (same : ∀ x y : X, label x = label y ↔ ∃ g : G, g • y = x) :
    MulAction.orbitRel.Quotient G X ≃ T :=
  Equiv.ofBijective
    (Quotient.lift label fun x y h =>
      (same x y).mpr (MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)))
    ⟨fun x y =>
      Quotient.inductionOn₂ x y fun x y h =>
        Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ((same x y).mp h))),
      fun t => let ⟨x, hx⟩ := onto t; ⟨Quotient.mk _ x, hx⟩⟩

private noncomputable def parabolicColor {n : Nat} {ι : Type}
    (f : Fin n → ι) (x : Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup f) : Fin n → ι :=
  (TauCeti.quotientFiberSubgroupEquiv f x).val

private theorem parabolicColor_injective {n : Nat} {ι : Type} (f : Fin n → ι) :
    Function.Injective (parabolicColor f) :=
  fun _ _ h => (TauCeti.quotientFiberSubgroupEquiv f).injective (Subtype.ext h)

private theorem parabolicColor_count {n : Nat} {ι : Type} [d : DecidableEq ι]
    (f : Fin n → ι) (x : Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup f) (i : ι) :
    parabolicCount (parabolicColor f x) i = parabolicCount f i := by
  simp only [parabolicCount_decEq d (Classical.decEq ι)]
  exact (TauCeti.quotientFiberSubgroupEquiv f x).property i

private theorem parabolicColor_smul {n : Nat} {ι : Type}
    (f : Fin n → ι) (σ : Equiv.Perm (Fin n))
    (x : Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup f) :
    parabolicColor f (σ • x) = parabolicColor f x ∘ ⇑(σ⁻¹) :=
  TauCeti.quotientFiberSubgroupEquiv_smul f σ x

private theorem parabolicColor_exists {n : Nat} {ι : Type} [d : DecidableEq ι] (f g : Fin n → ι)
    (h : ∀ i, parabolicCount g i = parabolicCount f i) :
    ∃ x, parabolicColor f x = g := by
  let ordered := TauCeti.quotientFiberSubgroupEquiv f
  -- The quotient equivalence uses classical equality internally.
  let z := ordered.symm ⟨g, fun i => by
    change @parabolicCount n ι (Classical.decEq ι) g i =
      @parabolicCount n ι (Classical.decEq ι) f i
    simpa only [parabolicCount_decEq d (Classical.decEq ι)] using h i⟩
  exact ⟨z, congrArg Subtype.val (ordered.apply_symm_apply _)⟩

private theorem parabolicDoubleTable {n : Nat} {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : Fin n → ι) (g : Fin n → κ) :
    let Y := Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup g
    let H := TauCeti.fiberSubgroup f
    let Tables := {B : ι → κ → Nat //
      (∀ i, ∑ j, B i j = parabolicCount f i) ∧
      (∀ j, ∑ i, B i j = parabolicCount g j)}
    ∃ e : MulAction.orbitRel.Quotient H Y ≃ Tables,
      ∀ y : Y, (e (Quotient.mk (MulAction.orbitRel H Y) y)).val =
        fun i j => parabolicCount (fun p => (f p, parabolicColor g y p)) (i, j) := by
  dsimp only
  let Y := Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup g
  let H := TauCeti.fiberSubgroup f
  let joint (y : Y) (p : Fin n) := (f p, parabolicColor g y p)
  let B (y : Y) (i : ι) (j : κ) := parabolicCount (joint y) (i, j)
  let toTable (y : Y) :
      {A : ι → κ → Nat // (∀ i, ∑ j, A i j = parabolicCount f i) ∧
        (∀ j, ∑ i, A i j = parabolicCount g j)} :=
    ⟨B y, parabolicCount_pair f (parabolicColor g y), fun j =>
      (parabolicCount_pair_right f (parabolicColor g y) j).trans (parabolicColor_count g y j)⟩
  have onto : Function.Surjective toTable := by
    intro A
    have htotal : ∑ c : ι × κ, A.val c.1 c.2 = Fintype.card (Fin n) := by
      rw [Fintype.sum_prod_type, Fintype.card_fin]
      simp only [A.property.1, parabolicCount_total]
    obtain ⟨cells, hcells⟩ := TauCeti.exists_forall_card_filter_eq htotal
    let left := Prod.fst ∘ cells
    let right := Prod.snd ∘ cells
    have hpair : (fun p => (left p, right p)) = cells := rfl
    have hleft : ∀ i, parabolicCount left i = parabolicCount f i := by
      intro i
      rw [← parabolicCount_pair left right i, hpair]
      simpa only [parabolicCount, hcells] using A.property.1 i
    have hright : ∀ j, parabolicCount right j = parabolicCount g j := by
      intro j
      rw [← parabolicCount_pair_right left right j, hpair]
      simpa only [parabolicCount, hcells] using A.property.2 j
    -- Xiao §7.2, steps 1–2 assign the same offsets to corresponding cells
    -- in two consecutive-block orders. Realize the joint cells once and
    -- reindex their first projection to the actual fixed coloring f.
    obtain ⟨σ, hσ⟩ := (parabolicCount_comp_iff left f).mp hleft
    have hreindex : ∀ j, parabolicCount right j = parabolicCount (right ∘ σ) j :=
      (parabolicCount_comp_iff _ _).mpr ⟨σ, rfl⟩
    obtain ⟨y, hy⟩ := parabolicColor_exists g (right ∘ σ) fun j =>
      (hreindex j).symm.trans (hright j)
    have hjoint : joint y = cells ∘ σ := by
      funext p
      exact Prod.ext (congrFun hσ p).symm (congrFun hy p)
    refine ⟨y, Subtype.ext (funext fun i => funext fun j => ?_)⟩
    change parabolicCount (joint y) (i, j) = _
    rw [hjoint, ← (parabolicCount_comp_iff _ _).mpr ⟨σ, rfl⟩ (i, j)]
    exact hcells (i, j)
  have move (σ : H) (y : Y) : joint (σ • y) = joint y ∘ ⇑((σ : Equiv.Perm (Fin n))⁻¹) := by
    funext p
    exact Prod.ext ((TauCeti.mem_fiberSubgroup.mp (H.inv_mem σ.property)) p).symm
      (congrFun (parabolicColor_smul g σ y) p)
  have same (x y : Y) : toTable x = toTable y ↔ ∃ σ : H, σ • y = x := by
    constructor
    · intro h
      have hcounts : ∀ c, parabolicCount (joint y) c = parabolicCount (joint x) c := by
        rintro ⟨i, j⟩
        exact (congrFun (congrFun (congrArg Subtype.val h) i) j).symm
      obtain ⟨σ, hσ⟩ := (parabolicCount_comp_iff _ _).mp hcounts
      have hfix : σ ∈ H := TauCeti.mem_fiberSubgroup.mpr fun p =>
        congrArg Prod.fst (congrFun hσ p)
      refine ⟨⟨σ⁻¹, H.inv_mem hfix⟩, parabolicColor_injective g ?_⟩
      change parabolicColor g (σ⁻¹ • y) = parabolicColor g x
      rw [parabolicColor_smul, inv_inv]
      exact
        (funext fun p => congrArg Prod.snd (congrFun hσ p) :
          parabolicColor g y ∘ σ = parabolicColor g x)
    · rintro ⟨σ, rfl⟩
      apply Subtype.ext
      funext i j
      exact ((parabolicCount_comp_iff _ _).mpr ⟨_, (move σ y).symm⟩ (i, j)).symm
  exact ⟨parabolicOrbitEquiv toTable onto same, fun _ => rfl⟩

private theorem parabolicStabilizer {n : Nat} {X C : Type} [MulAction (Equiv.Perm (Fin n)) X]
    (label : X → Fin n → C) (injective : Function.Injective label)
    (move : ∀ (σ : Equiv.Perm (Fin n)) (x : X), label (σ • x) = label x ∘ ⇑(σ⁻¹))
    (x : X) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) x = TauCeti.fiberSubgroup (label x) := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, TauCeti.mem_fiberSubgroup, ← injective.eq_iff, move]
  constructor
  · intro h p
    have hp := congrFun h (σ p)
    simpa only [Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      using hp.symm
  · intro h
    funext p
    have hp := h (σ⁻¹ p)
    simpa only [Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      using hp.symm

theorem ParabolicOrbitTableClassification : (
∀ (n : Nat),
  let G := Equiv.Perm (Fin n)
  let fiberSize := fun {ι : Type} [DecidableEq ι] (f : Fin n → ι) (i : ι) =>
    Finset.card (Finset.filter (fun p => f p = i) Finset.univ)
  let block := fun {m : Nat} (α : Fin m → Nat) (hα : Finset.sum Finset.univ α = n)
      (p : Fin n) =>
    ((Equiv.symm (Equiv.trans (finSigmaFinEquiv (n := α)) (finCongr hα))) p).1
  let young := fun {m : Nat} (α : Fin m → Nat) (hα : Finset.sum Finset.univ α = n) =>
    TauCeti.fiberSubgroup (block α hα)
  let cosets := fun (H : Subgroup G) => G ⧸ H
  let doubleCosets := fun (H K : Subgroup G) =>
    MulAction.orbitRel.Quotient (↥H) (cosets K)
  let doubleCoset := fun (H K : Subgroup G) (σ : G) =>
    Quotient.mk (MulAction.orbitRel (↥H) (cosets K)) (σ : cosets K)
  let label := fun {m : Nat} (α : Fin m → Nat) (hα : Finset.sum Finset.univ α = n)
      (q : cosets (young α hα)) =>
    (TauCeti.quotientFiberSubgroupEquiv (block α hα) q).val
  (∀ (m : Nat) (α : Fin m → Nat) (hα : Finset.sum Finset.univ α = n),
    let OrderedPartitions := {f : Fin n → Fin m // ∀ i, fiberSize f i = α i}
    ∃ (e : Equiv (cosets (young α hα)) OrderedPartitions)
      (b : Module.Basis OrderedPartitions Complex (MonoidAlgebra Complex (cosets (young α hα)))),
      ∀ q, (e q).val = label α hα q ∧ b (e q) = MonoidAlgebra.single q 1) ∧
  (∀ (r s t : Nat) (α : Fin r → Nat) (β : Fin s → Nat) (γ : Fin t → Nat)
    (hα : Finset.sum Finset.univ α = n) (hβ : Finset.sum Finset.univ β = n)
    (hγ : Finset.sum Finset.univ γ = n),
    let X := cosets (young α hα)
    let Y := cosets (young β hβ)
    let Z := cosets (young γ hγ)
    let pairLabels := fun (x : X) (y : Y) (p : Fin n) =>
      (label α hα x p, label β hβ y p)
    let cellLabels := fun (u : X × Y × Z) (p : Fin n) =>
      (label α hα u.1 p, label β hβ u.2.1 p, label γ hγ u.2.2 p)
    let pairTable := fun (x : X) (y : Y) (i : Fin r) (j : Fin s) =>
      fiberSize (pairLabels x y) (i, j)
    let table := fun (u : X × Y × Z) (i : Fin r) (j : Fin s) (k : Fin t) =>
      fiberSize (cellLabels u) (i, j, k)
    let PairTables := {B : Fin r → Fin s → Nat //
      (∀ i, Finset.sum Finset.univ (B i) = α i) ∧
      (∀ j, Finset.sum Finset.univ (fun i => B i j) = β j)}
    let Tables := {A : Fin r → Fin s → Fin t → Nat //
      (∀ i, Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (A i j)) = α i) ∧
      (∀ j, Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (A i j)) = β j) ∧
      (∀ k, Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => A i j k)) = γ k)}
    let Orbits := MulAction.orbitRel.Quotient G (X × Y × Z)
    (∃ e : Equiv Orbits Tables,
      ∀ u : X × Y × Z,
        (e (Quotient.mk (MulAction.orbitRel G (X × Y × Z)) u)).val = table u) ∧
    (∀ u : X × Y × Z,
      let H := TauCeti.fiberSubgroup (cellLabels u)
      MulAction.stabilizer G u = H ∧
      Nonempty (MulEquiv (↥H)
        (∀ c : Fin r × Fin s × Fin t, Equiv.Perm {p : Fin n // cellLabels u p = c}))) ∧
    (∃ (e : Equiv (doubleCosets (young α hα) (young β hβ)) PairTables),
      ∀ σ : G, (e (doubleCoset (young α hα) (young β hβ) σ)).val =
        pairTable ((1 : G) : X) (σ : Y)) ∧
    (∀ (x : X) (y : Y),
      let H := TauCeti.fiberSubgroup (pairLabels x y)
      let Refinements := {A : Fin r → Fin s → Fin t → Nat //
        (∀ i j, Finset.sum Finset.univ (A i j) = pairTable x y i j) ∧
        (∀ k, Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => A i j k)) = γ k)}
      MulAction.stabilizer G (x, y) = H ∧
      ∃ (e : Equiv (doubleCosets H (young γ hγ)) Refinements),
        ∀ σ : G, (e (doubleCoset H (young γ hγ) σ)).val = table (x, y, (σ : Z))))
) :=
(by
  -- Pinned article, §1, first paragraph, p. 1. The double-coset interpretation
  -- cites Xiao §§5.2 and 5.4, and the margin model cites Pak–Panova §4.2.
  -- The numbered constructions below come from the Alphabeta Math Mackey
  -- companion's ParabolicDoubleCosetRepresentatives and FiniteParabolicIntersectionBlocks.
  -- Its two-family theorem assumes nonempty blocks in a finite Nat subtype
  -- and pins mathlib at 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9.
  -- Here the pinned TauCeti colorings implement both constructions on Fin n
  -- for all part sizes. Sym.ofFn_eq_ofFn_iff assembles the fiber equivalences
  -- internally, and fiberSubgroupMulEquivPiPerm supplies the stabilizer product.
  intro n G fiberSize block young cosets doubleCosets doubleCoset label
  have blockCount {m : Nat} (a : Fin m → Nat) (ha : (∑ i, a i) = n) (i : Fin m) :
      parabolicCount (block a ha) i = a i :=
    parabolicBlock_count a ha i
  constructor
  · intro m α hα OrderedPartitions
    -- §1: the fiber of the standard coloring is Fin (α i), including
    -- when α i = 0. Transport the coset basis along the coloring equivalence.
    let e : cosets (young α hα) ≃ OrderedPartitions :=
      (TauCeti.quotientFiberSubgroupEquiv (block α hα)).trans
        (Equiv.subtypeEquivRight fun f => by
          change (∀ i, @parabolicCount n (Fin m) (Classical.decEq (Fin m)) f i =
              @parabolicCount n (Fin m) (Classical.decEq (Fin m)) (block α hα) i) ↔
            (∀ i, parabolicCount f i = α i)
          simp only [parabolicCount_decEq (Classical.decEq (Fin m)) inferInstance, blockCount])
    refine ⟨e, (MonoidAlgebra.basis _ Complex).reindex e, fun q => ⟨rfl, ?_⟩⟩
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, MonoidAlgebra.basis_apply]
  · intro r s t α β γ hα hβ hγ
      X Y Z pairLabels cellLabels pairTable table PairTables Tables Orbits
    have pairMove (σ : G) (u : X × Y) :
        pairLabels (σ • u.1) (σ • u.2) =
          pairLabels u.1 u.2 ∘ ⇑(σ⁻¹) := by
      funext p
      exact Prod.ext
        (congrFun (parabolicColor_smul (block α hα) σ u.1) p)
        (congrFun (parabolicColor_smul (block β hβ) σ u.2) p)
    have tripleMove (σ : G) (u : X × Y × Z) :
        cellLabels (σ • u) = cellLabels u ∘ ⇑(σ⁻¹) := by
      funext p
      exact Prod.ext
        (congrFun (parabolicColor_smul (block α hα) σ u.1) p)
        (Prod.ext
          (congrFun (parabolicColor_smul (block β hβ) σ u.2.1) p)
          (congrFun (parabolicColor_smul (block γ hγ) σ u.2.2) p))
    have pairInj : Function.Injective (fun u : X × Y => pairLabels u.1 u.2) := by
      intro u v h
      exact Prod.ext
        (parabolicColor_injective (block α hα) (funext fun p => congrArg Prod.fst (congrFun h p)))
        (parabolicColor_injective (block β hβ) (funext fun p => congrArg Prod.snd (congrFun h p)))
    have tripleInj : Function.Injective cellLabels := by
      intro u v h
      exact Prod.ext
        (parabolicColor_injective (block α hα) (funext fun p => congrArg Prod.fst (congrFun h p)))
        (Prod.ext
          (parabolicColor_injective (block β hβ)
            (funext fun p => congrArg (fun c => c.2.1) (congrFun h p)))
          (parabolicColor_injective (block γ hγ)
            (funext fun p => congrArg (fun c => c.2.2) (congrFun h p))))
    have assocCount (c : Fin n → Fin r × Fin s × Fin t) (i : Fin r) (j : Fin s) (k : Fin t) :
        parabolicCount (fun p => (((c p).1, (c p).2.1), (c p).2.2)) ((i, j), k) =
          parabolicCount c (i, j, k) := by
      unfold parabolicCount
      congr 1
      ext p
      simp [Prod.ext_iff, and_assoc]
    have cellMargins (c : Fin n → Fin r × Fin s × Fin t) :
        (∀ i, (∑ j, ∑ k, parabolicCount c (i, j, k)) =
          parabolicCount (fun p => (c p).1) i) ∧
        (∀ j, (∑ i, ∑ k, parabolicCount c (i, j, k)) =
          parabolicCount (fun p => (c p).2.1) j) ∧
        (∀ k, (∑ i, ∑ j, parabolicCount c (i, j, k)) =
          parabolicCount (fun p => (c p).2.2) k) := by
      let first := fun p => (c p).1
      let second := fun p => (c p).2.1
      let third := fun p => (c p).2.2
      let pair := fun p => (first p, second p)
      refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
      · simpa only [Fintype.sum_prod_type] using
          parabolicCount_pair first (fun p => (c p).2) i
      · calc
          (∑ i, ∑ k, parabolicCount c (i, j, k)) = ∑ i, parabolicCount pair (i, j) :=
            by
              refine Finset.sum_congr rfl fun i _ => ?_
              have h := parabolicCount_pair pair third (i, j)
              dsimp only [pair, first, second, third] at h
              simpa only [assocCount] using h
          _ = _ := parabolicCount_pair_right first second j
      · have h := parabolicCount_pair_right pair third k
        dsimp only [pair, first, second, third] at h
        simpa only [Fintype.sum_prod_type, assocCount] using h
    have countsα (x : X) (i : Fin r) : parabolicCount (label α hα x) i = α i :=
      (parabolicColor_count (block α hα) x i).trans (blockCount α hα i)
    have countsβ (y : Y) (j : Fin s) : parabolicCount (label β hβ y) j = β j :=
      (parabolicColor_count (block β hβ) y j).trans (blockCount β hβ j)
    have countsγ (z : Z) (k : Fin t) : parabolicCount (label γ hγ z) k = γ k :=
      (parabolicColor_count (block γ hγ) z k).trans (blockCount γ hγ k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- §1: the three margins are projections of a joint fiber count.
      -- As in Xiao §7.2, steps 1–2, use one finite set of points for the
      -- cells in all projections. The realization lemma allocates the
      -- points by cardinality and allows blocks of size zero.
      let toTable (u : X × Y × Z) : Tables :=
        ⟨table u,
          fun i => ((cellMargins (cellLabels u)).1 i).trans (countsα u.1 i),
          fun j => ((cellMargins (cellLabels u)).2.1 j).trans (countsβ u.2.1 j),
          fun k => ((cellMargins (cellLabels u)).2.2 k).trans (countsγ u.2.2 k)⟩
      have onto : Function.Surjective toTable := by
        intro A
        have htotal : ∑ c : Fin r × Fin s × Fin t, A.val c.1 c.2.1 c.2.2 =
            Fintype.card (Fin n) := by
          simp only [Fintype.sum_prod_type, A.property.1, Fintype.card_fin, hα]
        obtain ⟨c, hc⟩ := TauCeti.exists_forall_card_filter_eq htotal
        have countCells (i : Fin r) (j : Fin s) (k : Fin t) :
            parabolicCount c (i, j, k) = A.val i j k := hc (i, j, k)
        obtain ⟨x, hx⟩ := parabolicColor_exists (block α hα) (fun p => (c p).1) (fun i => by
          rw [← (cellMargins c).1 i, blockCount α hα i]
          simpa only [countCells] using A.property.1 i)
        obtain ⟨y, hy⟩ := parabolicColor_exists (block β hβ) (fun p => (c p).2.1) (fun j => by
          rw [← (cellMargins c).2.1 j, blockCount β hβ j]
          simpa only [countCells] using A.property.2.1 j)
        obtain ⟨z, hz⟩ := parabolicColor_exists (block γ hγ) (fun p => (c p).2.2) (fun k => by
          rw [← (cellMargins c).2.2 k, blockCount γ hγ k]
          simpa only [countCells] using A.property.2.2 k)
        have hlabels : cellLabels (x, y, z) = c := by
          funext p
          exact Prod.ext (congrFun hx p) (Prod.ext (congrFun hy p) (congrFun hz p))
        refine ⟨(x, y, z), Subtype.ext (funext fun i => funext fun j => funext fun k => ?_)⟩
        change parabolicCount (cellLabels (x, y, z)) (i, j, k) = _
        rw [hlabels, countCells]
      have same (u v : X × Y × Z) : toTable u = toTable v ↔ ∃ σ : G, σ • v = u := by
        constructor
        · intro h
          have hcounts : ∀ c, parabolicCount (cellLabels v) c = parabolicCount (cellLabels u) c := by
            rintro ⟨i, j, k⟩
            exact (congrFun (congrFun (congrFun (congrArg Subtype.val h) i) j) k).symm
          -- The fiber permutation criterion assembles the cell bijections
          -- of §1. Take the inverse for the left action on cosets.
          obtain ⟨σ, hσ⟩ := (parabolicCount_comp_iff _ _).mp hcounts
          refine ⟨σ⁻¹, tripleInj ?_⟩
          rw [tripleMove, inv_inv]
          exact hσ
        · rintro ⟨σ, rfl⟩
          apply Subtype.ext
          funext i j k
          exact ((parabolicCount_comp_iff _ _).mpr ⟨_, (tripleMove σ v).symm⟩ (i, j, k)).symm
      exact ⟨parabolicOrbitEquiv toTable onto same, fun _ => rfl⟩
    · intro u H
      -- Xiao Proposition 7.1, companion intersection steps 1–3: preserving the joint cells
      -- is equivalent to preserving their component blocks. The checked
      -- fiber subgroup isomorphism gives the direct product on these cells.
      exact ⟨parabolicStabilizer cellLabels tripleInj tripleMove u,
        ⟨TauCeti.fiberSubgroupMulEquivPiPerm (cellLabels u)⟩⟩
    · obtain ⟨e, he⟩ := parabolicDoubleTable (block α hα) (block β hβ)
      let margins : _ ≃ PairTables := Equiv.subtypeEquivRight fun B => by
        change ((∀ i, (∑ j, B i j) = parabolicCount (block α hα) i) ∧
            (∀ j, (∑ i, B i j) = parabolicCount (block β hβ) j)) ↔
          ((∀ i, (∑ j, B i j) = α i) ∧ (∀ j, (∑ i, B i j) = β j))
        simp only [blockCount]
      refine ⟨e.trans margins, fun σ => ?_⟩
      change (e (Quotient.mk (MulAction.orbitRel (↥(young α hα)) Y) (σ : Y))).val =
        pairTable ((1 : G) : X) (σ : Y)
      rw [he]
      have hone : label α hα ((1 : G) : X) = block α hα := by
        simpa only [inv_one, Equiv.Perm.coe_one, Function.comp_id] using
          TauCeti.quotientFiberSubgroupEquiv_mk (block α hα) (1 : Equiv.Perm (Fin n))
      funext i j
      change parabolicCount (fun p => (block α hα p, label β hβ (σ : Y) p)) (i, j) =
        parabolicCount (pairLabels ((1 : G) : X) (σ : Y)) (i, j)
      simp only [pairLabels, hone]
    · intro x y H Refinements
      refine ⟨parabolicStabilizer (fun u : X × Y => pairLabels u.1 u.2)
        pairInj pairMove (x, y), ?_⟩
      -- Apply Xiao §7.2, steps 1–2 again, with the actual pair cells as
      -- the fixed blocks. The coloring construction applies to empty cells.
      obtain ⟨e, he⟩ := parabolicDoubleTable (pairLabels x y) (block γ hγ)
      let curry := Equiv.curry (Fin r) (Fin s) (Fin t → Nat)
      let refinement : _ ≃ Refinements := curry.subtypeEquiv (fun B => by
        change ((∀ ij : Fin r × Fin s, (∑ k, B ij k) = parabolicCount (pairLabels x y) ij) ∧
            (∀ k, (∑ ij : Fin r × Fin s, B ij k) = parabolicCount (block γ hγ) k)) ↔
          ((∀ i j, (∑ k, B (i, j) k) = pairTable x y i j) ∧
            (∀ k, (∑ i, ∑ j, B (i, j) k) = γ k))
        simp only [Fintype.sum_prod_type, blockCount]
        exact and_congr
          ⟨fun h i j => h (i, j), fun h ij => h ij.1 ij.2⟩ Iff.rfl)
      refine ⟨e.trans refinement, fun σ => ?_⟩
      change curry (e (Quotient.mk (MulAction.orbitRel (↥H) Z) (σ : Z))).val =
        table (x, y, (σ : Z))
      rw [he]
      funext i j k
      change parabolicCount (fun p => (pairLabels x y p, label γ hγ (σ : Z) p)) ((i, j), k) =
        parabolicCount (cellLabels (x, y, (σ : Z))) (i, j, k)
      exact assocCount (cellLabels (x, y, (σ : Z))) i j k)

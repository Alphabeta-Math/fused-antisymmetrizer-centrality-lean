import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.MatrixUnitHigmanTrace
import FusedCentrality.HeckeCanonicalTraceDuality
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.SplitSymmetricTraceWeights
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
namespace RelativeNormCharacterFormulaProof

open TauCeti TauCeti.TypeAHeckeAlgebra Equiv.Perm
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K]

private def tensorSplit {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : I → Type} {b : J → Type}
    [∀ i, Fintype (a i)] [∀ j, Fintype (b j)]
    [∀ i, DecidableEq (a i)] [∀ j, DecidableEq (b j)]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K))
    (f : B ≃ₐ[K] (∀ j, Matrix (b j) (b j) K)) :
    A ⊗[K] B ≃ₐ[K] (∀ ij : I × J, Matrix (a ij.1 × b ij.2) (a ij.1 × b ij.2) K) :=
  let MA (i : I) := Matrix (a i) (a i) K
  let MB (j : J) := Matrix (b j) (b j) K
  let uncurry :
      (∀ j i, Matrix (a i × b j) (a i × b j) K) ≃ₐ[K]
        (∀ ij : I × J, Matrix (a ij.1 × b ij.2) (a ij.1 × b ij.2) K) :=
    { toFun := fun g ij => g ij.2 ij.1
      invFun := fun g j i => g (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  (Algebra.TensorProduct.congr e f).trans <|
    (Algebra.TensorProduct.piRight K K (∀ i, MA i) MB).trans <|
    (AlgEquiv.piCongrRight fun j =>
      (Algebra.TensorProduct.comm K (∀ i, MA i) (MB j)).trans <|
      (Algebra.TensorProduct.piRight K K (MB j) MA).trans <|
      AlgEquiv.piCongrRight fun i =>
        (Algebra.TensorProduct.comm K (MB j) (MA i)).trans
          (Matrix.kroneckerAlgEquiv (a i) (b j) K)).trans uncurry

private theorem tensorSplit_tmul {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : I → Type} {b : J → Type}
    [∀ i, Fintype (a i)] [∀ j, Fintype (b j)]
    [∀ i, DecidableEq (a i)] [∀ j, DecidableEq (b j)]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K))
    (f : B ≃ₐ[K] (∀ j, Matrix (b j) (b j) K)) (x : A) (y : B) (ij : I × J) :
    tensorSplit e f (x ⊗ₜ[K] y) ij = Matrix.kronecker (e x ij.1) (f y ij.2) := rfl

private theorem primitiveTrace {I : Type} [Fintype I] [DecidableEq I] {a : I → Type}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)]
    {A : Type} [Ring A] [Algebra K A]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K)) (τ : A →ₗ[K] K) (s : I → Kˣ)
    (hτ : ∀ x, τ x = ∑ i, (↑(s i) : K)⁻¹ * (e x i).trace)
    (i : I) (p : a i) :
    τ (e.symm (Pi.single i (Matrix.single p p 1))) = (↑(s i) : K)⁻¹ := by
  rw [hτ, e.apply_symm_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, Matrix.trace_single_eq_same, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, Matrix.trace_zero, mul_zero]
  · simp

private theorem primitive_idempotent {I : Type} [DecidableEq I] {a : I → Type}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)]
    {A : Type} [Ring A] [Algebra K A]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K)) (i : I) (p : a i) :
    IsIdempotentElem (e.symm (Pi.single i (Matrix.single p p 1))) := by
  apply IsIdempotentElem.map (f := e.symm)
  let E : ∀ j, Matrix (a j) (a j) K := Pi.single i (Matrix.single p p 1)
  change E * E = E
  funext j
  by_cases h : j = i
  · subst j
    simp [E, Pi.mul_apply, Matrix.single_mul_single_same]
  · simp [E, Pi.mul_apply, Pi.single_eq_of_ne h]

private theorem centerExpansion {I : Type} [Fintype I] [DecidableEq I] {a : I → Type}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)]
    {A : Type} [Ring A] [Algebra K A]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K)) (p : ∀ i, a i)
    (c : Subalgebra.center K A) :
    c.val = ∑ i, (e c.val i (p i) (p i)) • e.symm (Pi.single i 1) := by
  have scalar (i : I) : e c.val i = (e c.val i (p i) (p i)) • (1 : Matrix (a i) (a i) K) := by
    have hc := Subalgebra.mem_center_iff.mp c.property
    have hcomm (u v : a i) : Commute (Matrix.single u v 1) (e c.val i) := by
      have h := congrArg (fun x : A => e x i)
        (hc (e.symm (Pi.single i (Matrix.single u v 1))))
      change Matrix.single u v 1 * e c.val i = e c.val i * Matrix.single u v 1
      simpa only [map_mul, Pi.mul_apply, e.apply_symm_apply, Pi.single_eq_same] using h
    obtain ⟨k, hk⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr hcomm
    rw [← hk, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.smul_one_eq_diagonal]
  apply e.injective
  rw [map_sum]
  simp only [map_smul, e.apply_symm_apply]
  have hterm (i : I) : e c.val i (p i) (p i) •
      (Pi.single i 1 : ∀ j, Matrix (a j) (a j) K) = Pi.single i (e c.val i) := by
    rw [← Pi.single_smul, ← scalar i]
  simp_rw [hterm]
  exact (Finset.univ_sum_single (e c.val)).symm

private theorem matrixTraceIdempotent {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (h : IsIdempotentElem M) :
    M.trace = (Module.finrank K (LinearMap.range M.toLin') : K) := by
  have hLin : IsIdempotentElem M.toLin' := h.map Matrix.toLinAlgEquiv'
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ hLin).trace

private def incl (q : Kˣ) (r s : Nat) :
    TypeAHeckeAlgebra K q r ⊗[K] TypeAHeckeAlgebra K q s →ₐ[K] TypeAHeckeAlgebra K q (r + s) :=
  Algebra.TensorProduct.lift (castAdd K q r s) (natAdd K q r s) commute_castAdd_natAdd

private def traceB (q : Kˣ) (r s : Nat) :
    TypeAHeckeAlgebra K q r ⊗[K] TypeAHeckeAlgebra K q s →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp
    (TensorProduct.map (canonicalTrace (q := q) (permCoxeterSystem r))
      (canonicalTrace (q := q) (permCoxeterSystem s)))

private theorem traceB_tmul (q : Kˣ) (r s : Nat)
    (a : TypeAHeckeAlgebra K q r) (b : TypeAHeckeAlgebra K q s) :
    traceB q r s (a ⊗ₜ[K] b) = canonicalTrace (permCoxeterSystem r) a *
      canonicalTrace (permCoxeterSystem s) b := by
  simp [traceB, smul_eq_mul]

variable {q : Kˣ}

-- Alphabeta Math, parabolic freeness step 2.1 sends each restricted
-- basis element to its ambient lift. Here the two maps use the same unit q
-- as the ambient algebra. Matching the generators sends each reduced
-- expression to its reindexed word, and length preservation proves reducedness.
-- https://alphabetamath.cc/item/thm-hh-parabolic-hecke-freeness-and-induced-bases
private theorem mapTw {a b : Nat}
    (f : TypeAHeckeAlgebra K q a →ₐ[K] TypeAHeckeAlgebra K q b)
    (g : Equiv.Perm (Fin a) →* Equiv.Perm (Fin b))
    (j : Fin (a - 1) → Fin (b - 1))
    (hs : ∀ i, g ((permCoxeterSystem a).simple i) = (permCoxeterSystem b).simple (j i))
    (hT : ∀ i, f (T q i) = T q (j i))
    (hlen : ∀ w, (permCoxeterSystem b).length (g w) = (permCoxeterSystem a).length w)
    (w : Equiv.Perm (Fin a)) :
    f (Tw q (permCoxeterSystem a) w) = Tw q (permCoxeterSystem b) (g w) := by
  have word (u : List (Fin (a - 1))) :
      g ((permCoxeterSystem a).wordProd u) = (permCoxeterSystem b).wordProd (u.map j) := by
    induction u with
    | nil => simp only [CoxeterSystem.wordProd_nil, List.map_nil, map_one]
    | cons i u ih =>
      simp only [CoxeterSystem.wordProd_cons, List.map_cons, map_mul, hs, ih]
  obtain ⟨u, hu, rfl⟩ := (permCoxeterSystem a).exists_isReduced w
  have hju : (permCoxeterSystem b).IsReduced (u.map j) := by
    rw [CoxeterSystem.IsReduced, ← word, hlen, hu.eq, List.length_map]
  rw [word, Tw_wordProd _ hu, Tw_wordProd _ hju, map_list_prod]
  simp only [List.map_map, Function.comp_def, hT]

private theorem blockProduct (r s : Nat)
    (v : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin s)) :
    castAdd K q r s (Tw q (permCoxeterSystem r) v) *
      natAdd K q r s (Tw q (permCoxeterSystem s) w) =
        Tw q (permCoxeterSystem (r + s)) (finSumPerm v w) := by
  let gL := (finSumPermHom r s).comp (MonoidHom.inl (Equiv.Perm (Fin r)) (Equiv.Perm (Fin s)))
  let gR := (finSumPermHom r s).comp (MonoidHom.inr (Equiv.Perm (Fin r)) (Equiv.Perm (Fin s)))
  have left : castAdd K q r s (Tw q (permCoxeterSystem r) v) =
      Tw q (permCoxeterSystem (r + s)) (finSumPerm v 1) := by
    change _ = Tw q (permCoxeterSystem (r + s)) (gL v)
    apply mapTw _ gL (fun i => ⟨i, by omega⟩)
    · intro i
      change finSumPerm ((permCoxeterSystem r).simple i) (1 : Equiv.Perm (Fin s)) = _
      simpa only [permCoxeterSystem_simple] using finSumPerm_transposition_one (l := s) i
    · exact castAdd_T
    · intro u
      change (permCoxeterSystem (r + s)).length (finSumPerm u (1 : Equiv.Perm (Fin s))) = _
      rw [permCoxeterSystem_length_finSumPerm, CoxeterSystem.length_one, add_zero]
  have right : natAdd K q r s (Tw q (permCoxeterSystem s) w) =
      Tw q (permCoxeterSystem (r + s)) (finSumPerm 1 w) := by
    change _ = Tw q (permCoxeterSystem (r + s)) (gR w)
    apply mapTw _ gR (fun i => ⟨r + i, by omega⟩)
    · intro i
      change finSumPerm (1 : Equiv.Perm (Fin r)) ((permCoxeterSystem s).simple i) = _
      simpa only [permCoxeterSystem_simple] using finSumPerm_one_transposition (k := r) i
    · exact natAdd_T
    · intro u
      change (permCoxeterSystem (r + s)).length (finSumPerm (1 : Equiv.Perm (Fin r)) u) = _
      rw [permCoxeterSystem_length_finSumPerm, CoxeterSystem.length_one, zero_add]
  have hmul : finSumPerm v (1 : Equiv.Perm (Fin s)) *
      finSumPerm (1 : Equiv.Perm (Fin r)) w = finSumPerm v w := by
    rw [finSumPerm_mul, mul_one, one_mul]
  -- Apply the length-additive product argument of parabolic freeness
  -- step 1.2 to the two adjacent blocks. The two-block length identity
  -- supplies the premise, including when either block has zero strands.
  let cs := permCoxeterSystem (r + s)
  have hadd : cs.length (finSumPerm v 1 * finSumPerm 1 w) =
      cs.length (finSumPerm v 1) + cs.length (finSumPerm 1 w) := by
    rw [hmul]
    simp only [cs, permCoxeterSystem_length_finSumPerm, CoxeterSystem.length_one,
      add_zero, zero_add]
  rw [left, right, Tw_mul_Tw cs hadd, hmul]


private abbrev Hecke (q : Kˣ) (n : Nat) := TypeAHeckeAlgebra K q n
private abbrev W (n : Nat) := Equiv.Perm (Fin n)
private abbrev liftW (q : Kˣ) (n : Nat) := Tw q (permCoxeterSystem n)
private abbrev traceH (q : Kˣ) (n : Nat) := canonicalTrace (q := q) (permCoxeterSystem n)

private def pbw (q : Kˣ) (n : Nat) : Module.Basis (W n) K (Hecke q n) :=
  basisTw q (permCoxeterSystem n)

private def pbwDual (q : Kˣ) (n : Nat) : Module.Basis (W n) K (Hecke q n) :=
  (pbw q n).reindex (Equiv.inv (W n))

private theorem pbw_apply (n : Nat) (w : W n) : pbw q n w = liftW q n w := by
  rw [pbw, coe_basisTw]

private theorem pbwDual_apply (n : Nat) (w : W n) : pbwDual q n w = liftW q n w⁻¹ := by
  rw [pbwDual, Module.Basis.reindex_apply, pbw_apply]
  rfl

private theorem traceH_pair (n : Nat) (v w : W n) :
    traceH q n (pbw q n v * pbwDual q n w) = if v = w then 1 else 0 := by
  rw [pbw_apply, pbwDual_apply, canonicalTrace_Tw_mul_Tw]
  simp only [mul_inv_eq_one]

private theorem traceB_pair (r s : Nat) (v w : W r × W s) :
    traceB q r s ((pbw q r |>.tensorProduct (pbw q s)) v *
      (pbwDual q r |>.tensorProduct (pbwDual q s)) w) = if v = w then 1 else 0 := by
  rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
    Algebra.TensorProduct.tmul_mul_tmul, traceB_tmul, traceH_pair, traceH_pair]
  by_cases h₁ : v.1 = w.1 <;> by_cases h₂ : v.2 = w.2 <;> simp [Prod.ext_iff, h₁, h₂]

private theorem traceB_perfect (r s : Nat) (a : Hecke q r ⊗[K] Hecke q s)
    (ha : ∀ b, traceB q r s (a * b) = 0) : a = 0 := by
  let x := (pbw q r).tensorProduct (pbw q s)
  let y := (pbwDual q r).tensorProduct (pbwDual q s)
  have hcoord (w : W r × W s) :
      (traceB q r s).comp (LinearMap.mulRight K (y w)) = x.coord w := by
    apply x.ext
    intro v
    change traceB q r s (x v * y w) = x.coord w (x v)
    rw [traceB_pair, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  apply x.repr.injective
  ext w
  change x.coord w a = (x.repr 0) w
  rw [← hcoord]
  simpa using ha (y w)

private def casimir {A : Type} [Ring A] [Algebra K A] {I : Type} [Fintype I]
    (x y : Module.Basis I K A) : A →ₗ[K] A :=
  ∑ i, LinearMap.mulLeftRight K (x i, y i)

private theorem casimir_apply {A : Type} [Ring A] [Algebra K A] {I : Type} [Fintype I]
    (x y : Module.Basis I K A) (b : A) :
    casimir x y b = ∑ i, x i * b * y i := by
  simp only [casimir, LinearMap.sum_apply, LinearMap.mulLeftRight_apply, mul_assoc]

private def normMap (q : Kˣ) (r s : Nat)
    (D : Finset (W (r + s))) : Hecke q r ⊗[K] Hecke q s →ₗ[K] Hecke q (r + s) :=
  (∑ d ∈ D, LinearMap.mulLeftRight K (liftW q (r + s) d, liftW q (r + s) d⁻¹)).comp
    (incl q r s).toLinearMap

private theorem normMap_apply (r s : Nat) (D : Finset (W (r + s))) (b : Hecke q r ⊗[K] Hecke q s) :
    normMap q r s D b = ∑ d ∈ D, liftW q (r + s) d * incl q r s b * liftW q (r + s) d⁻¹ := by
  simp only [normMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.sum_apply, LinearMap.mulLeftRight_apply, mul_assoc]

private abbrev minRep (r s : Nat) :=
  (permCoxeterSystem (r + s)).IsMinimalCosetRep (blockParabolicSet r s)

private def cosetEquiv (r s : Nat) :
    {d : W (r + s) // minRep r s d} × (W r × W s) ≃ W (r + s) := by
  let g := finSumPermHom r s
  have hmem (v : W r × W s) : g v ∈ (permCoxeterSystem (r + s)).parabolic
      (blockParabolicSet r s) := by
    rw [permCoxeterSystem_parabolic_blockParabolicSet]
    exact ⟨v, rfl⟩
  let eJ : W r × W s ≃ (permCoxeterSystem (r + s)).parabolic (blockParabolicSet r s) :=
    Equiv.ofBijective (fun v => ⟨g v, hmem v⟩) ⟨
      fun _ _ h => finSumPermHom_injective r s (congrArg Subtype.val h), by
        rintro ⟨u, hu⟩
        rw [permCoxeterSystem_parabolic_blockParabolicSet] at hu
        obtain ⟨v, hv⟩ := hu
        exact ⟨v, Subtype.ext hv⟩⟩
  exact (Equiv.prodCongr (Equiv.refl _) eJ).trans
    ((permCoxeterSystem (r + s)).minimalCosetRepProdParabolicEquiv (blockParabolicSet r s))

private theorem cosetEquiv_apply (r s : Nat) (d : {d : W (r+s) // minRep r s d}) (v : W r × W s) :
    cosetEquiv r s (d, v) = d.val * finSumPermHom r s v := rfl

private theorem blockLift (r s : Nat) (v : W r × W s) :
    incl q r s ((pbw q r).tensorProduct (pbw q s) v) =
      liftW q (r + s) (finSumPermHom r s v) := by
  rcases v with ⟨v, w⟩
  simpa only [incl, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.lift_tmul,
    pbw_apply, finSumPermHom_apply] using blockProduct (q := q) r s v w

private theorem blockLift_dual (r s : Nat) (v : W r × W s) :
    incl q r s ((pbwDual q r).tensorProduct (pbwDual q s) v) =
      liftW q (r + s) (finSumPermHom r s v)⁻¹ := by
  rw [← map_inv (finSumPermHom r s)]
  have hv : v⁻¹ = (v.1⁻¹, v.2⁻¹) := rfl
  convert blockLift (q := q) r s v⁻¹ using 2
  rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
    pbw_apply, pbw_apply, pbwDual_apply, pbwDual_apply]

-- Parabolic freeness, steps 1.2 and 2.1, supplies the one-sided PBW
-- factorization used in Lemma 7.2. The checked double-coset supplier is
-- about a different block geometry. The Coxeter result below applies to
-- the reviewed two blocks for all r and s, including an empty right block.
private theorem casimir_norm (r s : Nat) (D : Finset (W (r + s)))
    (hD : ∀ d, d ∈ D ↔ minRep r s d) (b : Hecke q r ⊗[K] Hecke q s) :
    casimir (pbw q (r + s)) (pbwDual q (r + s)) (incl q r s b) =
      normMap q r s D (casimir ((pbw q r).tensorProduct (pbw q s))
        ((pbwDual q r).tensorProduct (pbwDual q s)) b) := by
  classical
  letI : Fintype {d : W (r + s) // minRep r s d} := Fintype.ofFinite _
  let x := (pbw q r).tensorProduct (pbw q s)
  let y := (pbwDual q r).tensorProduct (pbwDual q s)
  let cs := permCoxeterSystem (r + s)
  rw [casimir_apply, normMap_apply, casimir_apply]
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_subtype D hD]
  let term (p : {d : W (r + s) // minRep r s d} × (W r × W s)) :=
    liftW q (r + s) p.1.val * (incl q r s (x p.2) * incl q r s b * incl q r s (y p.2)) *
      liftW q (r + s) p.1.val⁻¹
  change _ = ∑ d, ∑ v, term (d, v)
  rw [← Fintype.sum_prod_type term]
  refine Finset.sum_equiv (cosetEquiv r s).symm (fun _ => by simp) ?_
  intro w _
  rcases he : (cosetEquiv r s).symm w with ⟨d, v⟩
  have hw : w = d.val * finSumPermHom r s v := by
    rw [← cosetEquiv_apply, ← he, Equiv.apply_symm_apply]
  have hv : finSumPermHom r s v ∈ cs.parabolic (blockParabolicSet r s) := by
    rw [permCoxeterSystem_parabolic_blockParabolicSet]
    exact ⟨v, rfl⟩
  have hlen := cs.length_mul_of_isMinimalCosetRep d.property hv
  have hinv : cs.length ((finSumPermHom r s v)⁻¹ * d.val⁻¹) =
      cs.length ((finSumPermHom r s v)⁻¹) + cs.length (d.val⁻¹) := by
    rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv, hlen, Nat.add_comm]
  change _ = liftW q (r + s) d.val * (incl q r s (x v) * incl q r s b *
    incl q r s (y v)) * liftW q (r + s) d.val⁻¹
  rw [pbw_apply, pbwDual_apply, hw, mul_inv_rev,
    ← Tw_mul_Tw cs hlen, ← Tw_mul_Tw cs hinv, blockLift, blockLift_dual]
  simp only [mul_assoc]


-- The split trace weights (quantum audit, Step 4) are identified by
-- evaluating the trace on the designated rank-one diagonal unit.
-- MatrixUnitHigmanTrace then applies to the given dual bases.
private theorem splitCasimir {I : Type} [Fintype I] [DecidableEq I] {a : I → Type}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)] [∀ i, Nonempty (a i)]
    {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K)) (τ : A →ₗ[K] K)
    (hsym : ∀ x y, τ (x * y) = τ (y * x))
    (hnd : ∀ x, (∀ y, τ (x * y) = 0) → x = 0)
    {J : Type} [Fintype J] [DecidableEq J] (x y : Module.Basis J K A)
    (hdual : ∀ i j, τ (x i * y j) = if i = j then 1 else 0)
    (p : ∀ i, a i) :
    ∀ (b : A) (i : I), e (casimir x y b) i =
      ((τ (e.symm (Pi.single i (Matrix.single (p i) (p i) 1))))⁻¹ * (e b i).trace) •
        (1 : Matrix (a i) (a i) K) := by
  obtain ⟨s, hs⟩ := SplitSymmetricTraceWeights e τ hsym hnd
  intro b i
  have hdiag (j : J) : τ (x j * y j) = 1 := by simp [hdual]
  have hoff (j k : J) (h : j ≠ k) : τ (x j * y k) = 0 := by simp [hdual, h]
  rw [casimir_apply, primitiveTrace e τ s hs i (p i), inv_inv]
  exact (MatrixUnitHigmanTrace.{0, 0, 0, 0, 0, 0} e τ s hsym hnd hs x y hdiag hoff b).2 i

-- Lemma 7.2 applies the Higman calculation first in B and then in H.
-- The primitive unit has trace one in its own matrix block. The image
-- idempotent in H is a projection, so its trace is its range dimension.
-- This is the direct rank calculation behind the normalization checked in
-- the literature-errors report for Lemma 7.2. A central block identity in
-- place of the primitive unit would instead introduce its block dimension.
private theorem characterSum {I J : Type} [Fintype J] [DecidableEq J]
    {a : I → Type} {b : J → Type}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)]
    [∀ j, Fintype (b j)] [∀ j, DecidableEq (b j)]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (eh : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K))
    (eb : B ≃ₐ[K] (∀ j, Matrix (b j) (b j) K))
    (ι : B →ₐ[K] A) (N : B →ₗ[K] A) (CH : A →ₗ[K] A) (CB : B →ₗ[K] B)
    (p : ∀ j, b j) (sh : I → K) (sb : J → K)
    (hH : ∀ x i, eh (CH x) i = (sh i * (eh x i).trace) • (1 : Matrix (a i) (a i) K))
    (hB : ∀ x j, eb (CB x) j = (sb j * (eb x j).trace) • (1 : Matrix (b j) (b j) K))
    (hN : ∀ x, CH (ι x) = N (CB x)) (hsb : ∀ j, sb j ≠ 0)
    (c : Subalgebra.center K B) (i : I) :
    eh (N c.val) i =
      (sh i * ∑ j, (Module.finrank K (LinearMap.range
          ((eh (ι (eb.symm (Pi.single j (Matrix.single (p j) (p j) 1)))) i).toLin')) : K) *
          (eb c.val j (p j) (p j)) / sb j) • (1 : Matrix (a i) (a i) K) := by
  let f (j : J) := eb.symm (Pi.single j (Matrix.single (p j) (p j) 1))
  let z (j : J) := eb.symm (Pi.single j 1)
  let c₀ (j : J) := eb c.val j (p j) (p j)
  let F : A →ₐ[K] Matrix (a i) (a i) K := (Pi.evalAlgHom K _ i).comp eh.toAlgHom
  let M (j : J) := F (ι (f j))
  let rank (j : J) := (Module.finrank K (LinearMap.range (M j).toLin') : K)
  have hz (j : J) : CB (f j) = sb j • z j := by
    apply eb.injective
    funext k
    rw [hB, map_smul, Pi.smul_apply]
    change (sb k * (eb (eb.symm (Pi.single j (Matrix.single (p j) (p j) 1))) k).trace) • _ =
      sb j • eb (eb.symm (Pi.single j 1)) k
    simp only [eb.apply_symm_apply]
    by_cases hkj : k = j
    · subst k
      simp [Matrix.trace_single_eq_same]
    · simp [Pi.single_eq_of_ne hkj]
  have hzEval (j : J) : sb j • F (N (z j)) =
      (sh i * rank j) • (1 : Matrix (a i) (a i) K) := by
    have ht : (M j).trace = rank j :=
      matrixTraceIdempotent _ (((primitive_idempotent eb j (p j)).map ι).map F)
    calc
      sb j • F (N (z j)) = F (N (CB (f j))) := by rw [hz, map_smul, map_smul]
      _ = F (CH (ι (f j))) := by rw [hN]
      _ = _ := by
        change eh (CH (ι (f j))) i = _
        rw [hH]
        change (sh i * (M j).trace) • _ = _
        rw [ht]
  have hterm (j : J) : c₀ j • F (N (z j)) =
      (sh i * (rank j * c₀ j / sb j)) • (1 : Matrix (a i) (a i) K) := by
    calc
      _ = (c₀ j / sb j) • (sb j • F (N (z j))) := by
        rw [smul_smul, div_mul_cancel₀ _ (hsb j)]
      _ = _ := by
        rw [hzEval, smul_smul]
        congr 1
        ring
  change F (N c.val) = (sh i * ∑ j, rank j * c₀ j / sb j) • _
  calc
    F (N c.val) = ∑ j, c₀ j • F (N (z j)) := by
      rw [centerExpansion eb p c, map_sum, map_sum]
      simp only [map_smul]
      rfl
    _ = ∑ j, (sh i * (rank j * c₀ j / sb j)) • (1 : Matrix (a i) (a i) K) :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    _ = _ := by rw [Finset.mul_sum, Finset.sum_smul]

end
end RelativeNormCharacterFormulaProof

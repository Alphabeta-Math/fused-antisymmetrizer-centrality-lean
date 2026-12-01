import Mathlib.RingTheory.TensorProduct.Pi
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

set_option maxHeartbeats 2000000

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

private theorem tensorSplit_block {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : I → Type} {b : J → Type}
    [∀ i, Fintype (a i)] [∀ j, Fintype (b j)]
    [∀ i, DecidableEq (a i)] [∀ j, DecidableEq (b j)]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K))
    (f : B ≃ₐ[K] (∀ j, Matrix (b j) (b j) K)) (ij : I × J) (x : A ⊗[K] B) :
    tensorSplit e f x ij =
      ((TensorProduct.lift (Matrix.kroneckerBilinear (R := K) (α := K))).comp
        (TensorProduct.map ((LinearMap.proj ij.1).comp e.toLinearMap)
          ((LinearMap.proj ij.2).comp f.toLinearMap))) x := by
  have h : (LinearMap.proj ij).comp (tensorSplit e f).toLinearMap =
      (TensorProduct.lift (Matrix.kroneckerBilinear (R := K) (α := K))).comp
        (TensorProduct.map ((LinearMap.proj ij.1).comp e.toLinearMap)
          ((LinearMap.proj ij.2).comp f.toLinearMap)) := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, LinearMap.proj_apply,
      AlgEquiv.toLinearMap_apply, tensorSplit_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rfl
  exact congrArg (fun g : A ⊗[K] B →ₗ[K] _ => g x) h

private theorem tensorSplit_primitive {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : I → Type} {b : J → Type}
    [∀ i, Fintype (a i)] [∀ j, Fintype (b j)]
    [∀ i, DecidableEq (a i)] [∀ j, DecidableEq (b j)]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] (∀ i, Matrix (a i) (a i) K))
    (f : B ≃ₐ[K] (∀ j, Matrix (b j) (b j) K)) (i : I) (j : J) (p : a i) (q : b j) :
    e.symm (Pi.single i (Matrix.single p p 1)) ⊗ₜ[K]
      f.symm (Pi.single j (Matrix.single q q 1)) =
      (tensorSplit e f).symm (Pi.single (i, j) (Matrix.single (p, q) (p, q) 1)) := by
  apply (tensorSplit e f).injective
  rw [AlgEquiv.apply_symm_apply]
  funext ij
  rw [tensorSplit_tmul]
  simp only [e.apply_symm_apply, f.apply_symm_apply, Matrix.kronecker]
  rcases ij with ⟨i', j'⟩
  by_cases hi : i' = i
  · subst i'
    by_cases hj : j' = j
    · subst j'
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same,
        Matrix.single_kronecker_single, mul_one]
    · rw [Pi.single_eq_of_ne hj, Matrix.kronecker_zero,
        Pi.single_eq_of_ne (fun h => hj (congrArg Prod.snd h))]
  · rw [Pi.single_eq_of_ne hi, Matrix.zero_kronecker,
      Pi.single_eq_of_ne (fun h => hi (congrArg Prod.fst h))]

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

-- Adapt the checked PBW comparison in FusedCentrality.HeckeCanonicalTraceDuality.
-- Its exported trace equality is used below. The individual lift comparison
-- is private there, and the coset sum needs it before taking traces.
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
  -- step 1.3 to the two adjacent blocks. The two-block length identity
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

-- Alphabeta Math, canonical Hecke trace steps 3.1 and 4.1.
-- The pinned type-A trace calculation provides the duality in H by
-- length induction. In B the pairing is the product of these indicators.
-- https://alphabetamath.cc/item/thm-hh-canonical-hecke-trace-is-symmetric-and-perfect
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
  convert blockLift (q := q) r s v⁻¹ using 2
  rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
    pbw_apply, pbw_apply, pbwDual_apply, pbwDual_apply]
  rfl

-- Alphabeta Math, parabolic freeness steps 1.3 and 2.1. Step 1.3
-- gives w = d*u with d minimal in dJ, although the article calls
-- dJ a right coset. The checked double-coset supplier concerns a
-- different block geometry. The Coxeter factorization applies here
-- to every r and s, including an empty right block.
-- https://alphabetamath.cc/item/thm-hh-parabolic-hecke-freeness-and-induced-bases
private theorem casimir_norm (r s : Nat) (D : Finset (W (r + s)))
    (hD : ∀ d, d ∈ D ↔ minRep r s d) (b : Hecke q r ⊗[K] Hecke q s) :
    casimir (pbw q (r + s)) (pbwDual q (r + s)) (incl q r s b) =
      normMap q r s D (casimir ((pbw q r).tensorProduct (pbw q s))
        ((pbwDual q r).tensorProduct (pbwDual q s)) b) := by
  classical
  let _ : Fintype {d : W (r + s) // minRep r s d} := Fintype.ofFinite _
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
  have hlift : liftW q (r + s) (d.val * finSumPermHom r s v) =
      liftW q (r + s) d.val * liftW q (r + s) (finSumPermHom r s v) :=
    (Tw_mul_Tw cs hlen).symm
  have hliftInv : liftW q (r + s) ((finSumPermHom r s v)⁻¹ * d.val⁻¹) =
      liftW q (r + s) (finSumPermHom r s v)⁻¹ * liftW q (r + s) d.val⁻¹ :=
    (Tw_mul_Tw cs hinv).symm
  rw [pbw_apply, pbwDual_apply, hw, mul_inv_rev, hlift, hliftInv,
    show incl q r s (x v) = _ from blockLift r s v,
    show incl q r s (y v) = _ from blockLift_dual r s v]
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
-- https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md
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

private theorem endpoint (q : Kˣ)
    (regular : ∀ d : Nat, 0 < d →
      additiveContent ((q : K) ^ 2) (d : Int) ≠ 0)
    (hRestrict : ∀ r s : Nat, (traceH q (r + s)).comp (incl q r s).toLinearMap =
      traceB q r s) :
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
          (1 : Matrix (Tableau m lam) (Tableau m lam) K) := by
  classical
  intro N _ s r m H B inclusion cs minimum D Tw Tableau row split block τ τB
    primitive labels primitiveB blockB sH sB multiplicity c lam cScalar norm
  -- Use the finite product tensor equivalences and the Kronecker algebra
  -- equivalence to identify B with exactly the blocks in the statement.
  let e : B ≃ₐ[K] (∀ μ : labels, Matrix
      (Tableau r μ.1 × Tableau s μ.2) (Tableau r μ.1 × Tableau s μ.2) K) :=
    tensorSplit (split r) (split s)
  let rowB (μ : labels) := (row r μ.1, row s μ.2)
  have hblock (μ : labels) (x : B) : e x μ = blockB μ x :=
    tensorSplit_block (split r) (split s) μ x
  have hprim (μ : labels) :
      primitiveB μ = e.symm (Pi.single μ (Matrix.single (rowB μ) (rowB μ) 1)) := by
    rcases μ with ⟨μ₁, μ₂⟩
    exact tensorSplit_primitive (split r) (split s) μ₁ μ₂ (row r μ₁) (row s μ₂)
  let xB := (pbw q r).tensorProduct (pbw q s)
  let yB := (pbwDual q r).tensorProduct (pbwDual q s)
  let _ : FiniteDimensional K (H m) := Module.Finite.of_basis (pbw q m)
  let _ : FiniteDimensional K B := Module.Finite.of_basis xB
  let _ : ∀ μ : labels, Nonempty (Tableau r μ.1 × Tableau s μ.2) := fun μ => ⟨rowB μ⟩
  have hBsym (x y : B) : τB (x * y) = τB (y * x) := by
    change traceB q r s (x * y) = traceB q r s (y * x)
    rw [← hRestrict r s]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact canonicalTrace_mul_comm cs _ _
  have hHsym := canonicalTrace_mul_comm (q := q) cs
  have hHnd (x : H m) (hx : ∀ y, τ m (x * y) = 0) : x = 0 :=
    (forall_canonicalTrace_mul_eq_zero_iff (q := q) cs x).mp hx
  have hH := splitCasimir (split m) (τ m) hHsym hHnd (pbw q m) (pbwDual q m)
    (traceH_pair m) (row m)
  have hB := splitCasimir e τB hBsym (traceB_perfect r s) xB yB (traceB_pair r s) rowB
  have hB' (x : B) (μ : labels) :
      e (casimir xB yB x) μ = (sB μ * (e x μ).trace) •
        (1 : Matrix (Tableau r μ.1 × Tableau s μ.2) (Tableau r μ.1 × Tableau s μ.2) K) := by
    simpa only [← hprim] using hB x μ
  obtain ⟨weights, hw⟩ := SplitSymmetricTraceWeights e τB hBsym (traceB_perfect r s)
  have hnonzero (μ : labels) : sB μ ≠ 0 := by
    change (τB (primitiveB μ))⁻¹ ≠ 0
    rw [hprim, primitiveTrace e τB weights hw μ (rowB μ), inv_inv]
    exact Units.ne_zero _
  have hD (d : W m) : d ∈ D ↔ minRep r s d := by
    change d ∈ Finset.filter minimum Finset.univ ↔ minimum d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have result := characterSum (split m) e (incl q r s) (normMap q r s D)
    (casimir (pbw q m) (pbwDual q m)) (casimir xB yB) rowB sH sB
    hH hB' (casimir_norm r s D hD) hnonzero c lam
  change split m norm lam = _
  have hn : normMap q r s D c.val = norm := normMap_apply r s D c.val
  rw [← hn]
  refine result.trans ?_
  apply congrArg (fun k : K => k • (1 : Matrix (Tableau m lam) (Tableau m lam) K))
  apply congrArg (fun k : K => sH lam * k)
  apply Finset.sum_congr rfl
  intro μ _
  rw [← hprim μ, hblock μ]
  rfl

end
end RelativeNormCharacterFormulaProof

theorem RelativeNormCharacterFormula : (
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
) :=
(by
  -- Lemma 7.2 keeps both reviewed coefficient fields. For the trace
  -- restriction the complex supplier's premise follows in each arm of hq.
  refine ⟨?_, ?_⟩
  · intro q hq
    refine RelativeNormCharacterFormulaProof.endpoint q _ ?_
    exact (HeckeCanonicalTraceDuality.1 q (fun d hd he =>
      hq.elim id (fun h => (h d hd he).elim))).2
  · refine RelativeNormCharacterFormulaProof.endpoint _ _ ?_
    exact HeckeCanonicalTraceDuality.2.2)

#print axioms RelativeNormCharacterFormula

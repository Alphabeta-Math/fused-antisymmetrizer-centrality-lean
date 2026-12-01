private noncomputable abbrev typedCurlRelations {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
    (B : Subalgebra R H) : AddSubgroup (Finsupp (H × H) Int) :=
  let gen : H × H → Finsupp (H × H) Int := fun p => Finsupp.single p 1
  AddSubgroup.closure
    {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
      (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
      (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}

private abbrev typedCurlTensor {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
    (B : Subalgebra R H) :=
  HasQuotient.Quotient (Finsupp (H × H) Int) (typedCurlRelations B)

private noncomputable abbrev typedCurlPure {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
    (B : Subalgebra R H) (u v : H) : typedCurlTensor B :=
  QuotientAddGroup.mk' (typedCurlRelations B) (Finsupp.single (u, v) 1)

private def typedCurlIsBalanced {R H M : Type*} [CommRing R] [Ring H] [Algebra R H]
    [AddCommGroup M] (B : Subalgebra R H) (f : H × H → M) : Prop :=
  (∀ u u' v, f (u + u', v) = f (u, v) + f (u', v)) ∧
    (∀ u v v', f (u, v + v') = f (u, v) + f (u, v')) ∧
    (∀ (b : B) u v, f (u * b.val, v) = f (u, b.val * v))

private theorem typedCurlUniversal {R : Type u} {H : Type v}
    [CommRing R] [Ring H] [Algebra R H] (B : Subalgebra R H) :
    typedCurlIsBalanced B (fun p => typedCurlPure B p.1 p.2) ∧
    ∀ (M : Type w) [AddCommGroup M] (f : H × H → M), typedCurlIsBalanced B f →
      ∃! F : typedCurlTensor B →+ M, ∀ u v, F (typedCurlPure B u v) = f (u, v) := by
  let left : Module B H := Module.compHom H (Subalgebra.val B).toRingHom
  let right : Module (MulOpposite B) H :=
    Module.compHom H (RingHom.op (Subalgebra.val B).toRingHom)
  -- Use the owner quotient theorem through its registered endpoint. Restricting
  -- the regular actions makes the two balancing actions definitionally multiplication.
  have h := @BalancedTensorUniversalProperty.{v, v, v, w} B H H
    inferInstance inferInstance inferInstance right left
  exact ⟨h.1, fun M _ f hf => (h.2 M).1 ⟨f, hf⟩⟩

private theorem typedCurlScalar {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
    (B : Subalgebra R H) (c : R) (u v : H) :
    typedCurlPure B (algebraMap R H c * u) v =
      typedCurlPure B u (v * algebraMap R H c) := by
  have h := (typedCurlUniversal.{_, _, 0} B).1.2.2 (algebraMap R B c) u v
  change typedCurlPure B (u * algebraMap R H c) v =
    typedCurlPure B u (algebraMap R H c * v) at h
  rw [Algebra.commutes c u, ← Algebra.commutes c v]
  exact h

private theorem typedCurlPair {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
    (B : Subalgebra R H) (c : R) (S u v : H)
    (hS : S * S = 1 + c • S) :
    typedCurlPure B (S * u) v + typedCurlPure B (S * (S * u)) (v * S) =
      typedCurlPure B u (v * S) + typedCurlPure B (S * u) ((v * S) * S) := by
  -- Lemma 3.1 and Alphabeta Math's rank-one example, step 1.1, use
  -- the normalized quadratic. In the tensor the scalar correction
  -- passes between the two factors via balancing over B.
  -- https://alphabetamath.cc/item/ex-hh-rank-one-hecke-multiplication-in-both-normalizations
  have hp := (typedCurlUniversal.{_, _, 0} B).1
  have hleft (x y z : H) :
      typedCurlPure B (x + y) z = typedCurlPure B x z + typedCurlPure B y z :=
    hp.1 x y z
  have hright (x y z : H) :
      typedCurlPure B x (y + z) = typedCurlPure B x y + typedCurlPure B x z :=
    hp.2.1 x y z
  have correction : typedCurlPure B ((c • S) * u) (v * S) =
      typedCurlPure B (S * u) (v * (c • S)) := by
    simp only [Algebra.smul_def, mul_assoc]
    rw [typedCurlScalar, Algebra.commutes c S, ← mul_assoc v S]
  rw [← mul_assoc S S u, mul_assoc v S S, hS, add_mul, mul_add, one_mul, mul_one]
  change
    typedCurlPure B (S * u) v + typedCurlPure B (u + (c • S) * u) (v * S) =
      typedCurlPure B u (v * S) + typedCurlPure B (S * u) (v + v * (c • S))
  rw [hleft u ((c • S) * u) (v * S), hright (S * u) v (v * (c • S)), correction]
  ac_rfl

private theorem typedCurlFinish {R H G D : Type*} [CommRing R] [Ring H] [Algebra R H]
    (B : Subalgebra R H) (a : H) (ha : ∀ b : B, Commute a b.val)
    (T : G → H) (hT : Algebra.adjoin R (Set.range T) = ⊤)
    (DJ : Finset D) (U V : D → H)
    (hs : ∀ i, DJ.sum (fun d => typedCurlPure B (T i * U d) (V d)) =
      DJ.sum (fun d => typedCurlPure B (U d) (V d * T i))) :
    let X := typedCurlTensor B
    let p := typedCurlPure B
    let w := DJ.sum (fun d => p (U d) (V d))
    let z := DJ.sum (fun d => U d * a * V d)
    ∃ (left : H →+* AddMonoid.End X) (right : MulOpposite H →+* AddMonoid.End X),
      (∀ h u v, left h (p u v) = p (h * u) v) ∧
      (∀ h u v, right (MulOpposite.op h) (p u v) = p u (v * h)) ∧
      (∀ h k, Commute (left h) (right (MulOpposite.op k))) ∧
      (∀ h, left h w = right (MulOpposite.op h) w) ∧
      ∃ (cup : H →+ X) (coupon : AddMonoid.End X) (cap : X →+ H),
        (∀ h, cup h = left h w) ∧
        (∀ u v, coupon (p u v) = p (u * a) v) ∧
        (∀ u v, cap (p u v) = u * v) ∧
        (∀ h k, cup (h * k) = left h (cup k) ∧
          cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
        (∀ h x, coupon (left h x) = left h (coupon x) ∧
          coupon (right (MulOpposite.op h) x) = right (MulOpposite.op h) (coupon x)) ∧
        (∀ h x, cap (left h x) = h * cap x ∧
          cap (right (MulOpposite.op h) x) = cap x * h) ∧
        cap.comp (coupon.comp cup) = AddMonoidHom.mulRight z := by
  intro X p w z
  obtain ⟨hp, lift⟩ := typedCurlUniversal B
  have pAddL (u u' v : H) : p (u + u') v = p u v + p u' v := hp.1 u u' v
  have pAddR (u v v' : H) : p u (v + v') = p u v + p u v' := hp.2.1 u v v'
  have pBal (b : B) (u v : H) : p (u * b.val) v = p u (b.val * v) := hp.2.2 b u v
  have pZeroL (v : H) : p 0 v = 0 := by
    have h := pAddL 0 0 v
    rw [zero_add] at h
    exact add_left_cancel (show p 0 v + 0 = p 0 v + p 0 v by rwa [add_zero]) |>.symm
  have pZeroR (u : H) : p u 0 = 0 := by
    have h := pAddR u 0 0
    rw [zero_add] at h
    exact add_left_cancel (show p u 0 + 0 = p u 0 + p u 0 by rwa [add_zero]) |>.symm
  -- Uniqueness for balanced lifts gives extensionality on pure tensors.
  have extPure {M : Type _} [AddCommGroup M] (F F' : X →+ M)
      (h : ∀ u v, F (p u v) = F' (p u v)) : F = F' := by
    have hb : typedCurlIsBalanced B (fun x => F' (p x.1 x.2)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u u' v
        change F' (p (u + u') v) = F' (p u v) + F' (p u' v)
        rw [pAddL, map_add]
      · intro u v v'
        change F' (p u (v + v')) = F' (p u v) + F' (p u v')
        rw [pAddR, map_add]
      · intro b u v
        change F' (p (u * b.val) v) = F' (p u (b.val * v))
        rw [pBal]
    exact (lift M _ hb).unique h (fun _ _ => rfl)
  have leftBalanced (h : H) : typedCurlIsBalanced B (fun x => p (h * x.1) x.2) := by
    refine ⟨?_, fun u v v' => pAddR (h * u) v v', ?_⟩
    · intro u u' v
      change p (h * (u + u')) v = p (h * u) v + p (h * u') v
      rw [mul_add, pAddL]
    · intro b u v
      change p (h * (u * b.val)) v = p (h * u) (b.val * v)
      rw [← mul_assoc, pBal]
  have rightBalanced (h : H) : typedCurlIsBalanced B (fun x => p x.1 (x.2 * h)) := by
    refine ⟨fun u u' v => pAddL u u' (v * h), ?_, ?_⟩
    · intro u v v'
      change p u ((v + v') * h) = p u (v * h) + p u (v' * h)
      rw [add_mul, pAddR]
    · intro b u v
      change p (u * b.val) (v * h) = p u ((b.val * v) * h)
      rw [pBal, mul_assoc]
  have leftExists (h : H) : ∃ F : AddMonoid.End X, ∀ u v, F (p u v) = p (h * u) v :=
    (lift X _ (leftBalanced h)).exists
  have rightExists (h : MulOpposite H) :
      ∃ F : AddMonoid.End X, ∀ u v, F (p u v) = p u (v * h.unop) :=
    (lift X _ (rightBalanced h.unop)).exists
  choose L hL using leftExists
  choose S hS using rightExists
  let left : H →+* AddMonoid.End X :=
    { toFun := L
      map_zero' := by
        apply extPure
        intro u v
        change L 0 (p u v) = 0
        rw [hL, zero_mul, pZeroL]
      map_one' := by
        apply extPure
        intro u v
        change L 1 (p u v) = p u v
        rw [hL, one_mul]
      map_add' := by
        intro h k
        apply extPure
        intro u v
        change L (h + k) (p u v) = L h (p u v) + L k (p u v)
        rw [hL, hL, hL, add_mul, pAddL]
      map_mul' := by
        intro h k
        apply extPure
        intro u v
        change L (h * k) (p u v) = L h (L k (p u v))
        rw [hL, hL, hL, mul_assoc] }
  let right : MulOpposite H →+* AddMonoid.End X :=
    { toFun := S
      map_zero' := by
        apply extPure
        intro u v
        change S 0 (p u v) = 0
        rw [hS, MulOpposite.unop_zero, mul_zero, pZeroR]
      map_one' := by
        apply extPure
        intro u v
        change S 1 (p u v) = p u v
        rw [hS, MulOpposite.unop_one, mul_one]
      map_add' := by
        intro h k
        apply extPure
        intro u v
        change S (h + k) (p u v) = S h (p u v) + S k (p u v)
        rw [hS, hS, hS, MulOpposite.unop_add, mul_add, pAddR]
      map_mul' := by
        intro h k
        apply extPure
        intro u v
        change S (h * k) (p u v) = S h (S k (p u v))
        rw [hS, hS, hS, MulOpposite.unop_mul, mul_assoc] }
  have leftPure (h u v : H) : left h (p u v) = p (h * u) v := hL h u v
  have rightPure (h u v : H) : right (MulOpposite.op h) (p u v) = p u (v * h) :=
    hS (MulOpposite.op h) u v
  have commute (h k : H) : Commute (left h) (right (MulOpposite.op k)) := by
    apply extPure
    intro u v
    change left h (right (MulOpposite.op k) (p u v)) =
      right (MulOpposite.op k) (left h (p u v))
    rw [rightPure, leftPure, leftPure, rightPure]
  have expand (h : H) : left h w = DJ.sum (fun d => p (h * U d) (V d)) ∧
      right (MulOpposite.op h) w = DJ.sum (fun d => p (U d) (V d * h)) := by
    dsimp only [w]
    constructor
    · rw [map_sum]
      exact Finset.sum_congr rfl (fun d _ => leftPure h (U d) (V d))
    · rw [map_sum]
      exact Finset.sum_congr rfl (fun d _ => rightPure h (U d) (V d))
  -- Step 4.1 of Alphabeta Math's reduced-word independence proof uses
  -- the algebra generated by the simples. Here adjoin induction also
  -- handles scalars, by the same balancing used in the pair calculation.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have central (h : H) : left h w = right (MulOpposite.op h) w := by
    have hh : h ∈ Algebra.adjoin R (Set.range T) := hT.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction
      (p := fun x _ => left x w = right (MulOpposite.op x) w) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨i, rfl⟩
      obtain ⟨hl, hr⟩ := expand (T i)
      exact hl.trans ((hs i).trans hr.symm)
    · intro c
      obtain ⟨hl, hr⟩ := expand (algebraMap R H c)
      rw [hl, hr]
      exact Finset.sum_congr rfl (fun d _ => typedCurlScalar B c (U d) (V d))
    · intro x y _ _ hx hy
      rw [map_add, MulOpposite.op_add, map_add]
      change left x w + left y w = right (MulOpposite.op x) w + right (MulOpposite.op y) w
      rw [hx, hy]
    · intro x y _ _ hx hy
      rw [map_mul, MulOpposite.op_mul, map_mul]
      change left x (left y w) = right (MulOpposite.op y) (right (MulOpposite.op x) w)
      rw [hy]
      exact DFunLike.congr_fun (commute x y).eq w |>.trans
        (congrArg (fun t => right (MulOpposite.op y) t) hx)
  have couponBalanced : typedCurlIsBalanced B (fun x => p (x.1 * a) x.2) := by
    refine ⟨?_, fun u v v' => pAddR (u * a) v v', ?_⟩
    · intro u u' v
      change p ((u + u') * a) v = p (u * a) v + p (u' * a) v
      rw [add_mul, pAddL]
    · intro b u v
      change p ((u * b.val) * a) v = p (u * a) (b.val * v)
      rw [mul_assoc, ← (ha b).eq, ← mul_assoc, pBal]
  have capBalanced : typedCurlIsBalanced B (fun x => x.1 * x.2) :=
    ⟨add_mul, mul_add, fun b u v => mul_assoc u b.val v⟩
  obtain ⟨coupon, hCoupon, _⟩ := lift X _ couponBalanced
  obtain ⟨cap, hCap, _⟩ := lift H _ capBalanced
  have couponPure (u v : H) : coupon (p u v) = p (u * a) v := hCoupon u v
  have capPure (u v : H) : cap (p u v) = u * v := hCap u v
  let cup : H →+ X :=
    { toFun := fun h => left h w
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun h k => by rw [map_add]; rfl }
  refine ⟨left, right, leftPure, rightPure, commute, central, cup, coupon, cap,
    fun _ => rfl, couponPure, capPure, ?_, ?_, ?_, ?_⟩
  · intro h k
    change left (h * k) w = left h (left k w) ∧
      left (k * h) w = right (MulOpposite.op h) (left k w)
    rw [map_mul, map_mul]
    refine ⟨rfl, ?_⟩
    change left k (left h w) = right (MulOpposite.op h) (left k w)
    rw [central h]
    exact DFunLike.congr_fun (commute k h).eq w
  · intro h x
    have hl : coupon.comp (left h) = (left h).comp coupon := by
      apply extPure
      intro u v
      change coupon (left h (p u v)) = left h (coupon (p u v))
      rw [leftPure, couponPure, couponPure, leftPure, mul_assoc]
    have hr : coupon.comp (right (MulOpposite.op h)) =
        (right (MulOpposite.op h)).comp coupon := by
      apply extPure
      intro u v
      change coupon (right (MulOpposite.op h) (p u v)) =
        right (MulOpposite.op h) (coupon (p u v))
      rw [rightPure, couponPure, couponPure, rightPure]
    exact ⟨DFunLike.congr_fun hl x, DFunLike.congr_fun hr x⟩
  · intro h x
    have hl : cap.comp (left h) = (AddMonoidHom.mulLeft h).comp cap := by
      apply extPure
      intro u v
      change cap (left h (p u v)) = h * cap (p u v)
      rw [leftPure, capPure, capPure, mul_assoc]
    have hr : cap.comp (right (MulOpposite.op h)) = (AddMonoidHom.mulRight h).comp cap := by
      apply extPure
      intro u v
      change cap (right (MulOpposite.op h) (p u v)) = cap (p u v) * h
      rw [rightPure, capPure, capPure, mul_assoc]
    exact ⟨DFunLike.congr_fun hl x, DFunLike.congr_fun hr x⟩
  · ext h
    change cap (coupon (left h w)) = h * z
    rw [(expand h).1, map_sum, map_sum]
    dsimp only [z]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change cap (coupon (p (h * U d) (V d))) = h * (U d * a * V d)
    simp only [couponPure, capPure, mul_assoc]

private theorem typedCurlAscent {R : Type*} [CommRing R] {q : Units R}
    {m : Nat} (i : Fin (m - 1)) (d : Equiv.Perm (Fin m))
    (h : (TauCeti.permCoxeterSystem m).length ((TauCeti.permCoxeterSystem m).simple i * d) =
      (TauCeti.permCoxeterSystem m).length d + 1) :
    let cs := TauCeti.permCoxeterSystem m
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let T := TauCeti.TypeAHeckeAlgebra.T q i
    T * Tw d = Tw (cs.simple i * d) ∧
      Tw d⁻¹ * T = Tw ((cs.simple i * d)⁻¹) := by
  intro cs Tw T
  -- Alphabeta Math's reduced-word independence proof, step 2.1, uses
  -- length-additive concatenation in each direction. Reuse that calculation
  -- from the local CentralRelativeNorm proof, using Tw_mul_Tw. Inverting
  -- in the Coxeter group establishes the ascent for the positive reversed lift.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hLeft : cs.length (cs.simple i * d) = cs.length (cs.simple i) + cs.length d := by
    rw [cs.length_simple, Nat.add_comm]
    exact h
  have hRight : cs.length (d⁻¹ * cs.simple i) = cs.length d⁻¹ + cs.length (cs.simple i) := by
    rw [← cs.inv_simple i, ← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv,
      cs.length_simple]
    exact h
  have hReverse : (cs.simple i * d)⁻¹ = d⁻¹ * cs.simple i := by
    rw [mul_inv_rev, cs.inv_simple]
  constructor
  · simpa only [TauCeti.TypeAHeckeAlgebra.Tw_simple] using
      (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) cs hLeft)
  · rw [hReverse]
    simpa only [TauCeti.TypeAHeckeAlgebra.Tw_simple] using
      (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) cs hRight)


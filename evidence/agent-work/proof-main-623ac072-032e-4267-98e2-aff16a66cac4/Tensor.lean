-- The reviewed value uses the quotient of the free left H-module on M.
-- Transport the universal property in steps 2.1–4.1 of Alphabeta Math
-- thm-universal-property-of-module-tensor-products along maps between the quotients.
-- This implements the Definition's left H-action via the existing quotient module.
private theorem parabolicHecke_balancedInduction {R H : Type*}
    [CommRing R] [Ring H] [Algebra R H] (Hj : Subalgebra R H)
    (M : Type*) [AddCommGroup M] [Module Hj M] :
    let F := Finsupp M H
    let single : M → H → F := fun m h => Finsupp.single m h
    let relationsM : Set F := {x |
      (∃ m m' : M, x = single (m + m') 1 - (single m 1 + single m' 1)) ∨
      (∃ (k : Hj) (m : M), x = single m k.val - single (k • m) 1)}
    let K : Submodule H F := Submodule.span H relationsM
    let I := HasQuotient.Quotient F K
    let pure : H → M → I := fun h m => Submodule.mkQ K (single m h)
    (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
    (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
    (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
    (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
    (∀ (A : Type*) [AddCommGroup A] (b : H → M → A),
      (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
      (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
      (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
      ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) := by
  intro F single relationsM K I pure
  classical
  have mapFirst (h h' : H) (m : M) : pure (h + h') m = pure h m + pure h' m := by
    change K.mkQ (Finsupp.single m (h + h')) = _
    rw [Finsupp.single_add, map_add]
  have act (a h : H) (m : M) : a • pure h m = pure (a * h) m := by
    change a • K.mkQ (Finsupp.single m h) = _
    rw [← map_smul, Finsupp.smul_single]
    rfl
  have mapSecondOne (m m' : M) : pure 1 (m + m') = pure 1 m + pure 1 m' := by
    have hk : single (m + m') 1 - (single m 1 + single m' 1) ∈ K :=
      Submodule.subset_span (Or.inl ⟨m, m', rfl⟩ : _ ∈ relationsM)
    have hz := (Submodule.Quotient.mk_eq_zero K).mpr hk
    change K.mkQ _ = 0 at hz
    rwa [map_sub, map_add, sub_eq_zero] at hz
  have balanceOne (k : Hj) (m : M) : pure k.val m = pure 1 (k • m) := by
    have hk : single m k.val - single (k • m) 1 ∈ K :=
      Submodule.subset_span (Or.inr ⟨k, m, rfl⟩ : _ ∈ relationsM)
    have hz := (Submodule.Quotient.mk_eq_zero K).mpr hk
    change K.mkQ _ = 0 at hz
    rwa [map_sub, sub_eq_zero] at hz
  have mapSecond (h : H) (m m' : M) : pure h (m + m') = pure h m + pure h m' := by
    simpa only [smul_add, act, mul_one] using congrArg (h • ·) (mapSecondOne m m')
  have balance (h : H) (k : Hj) (m : M) : pure (h * k.val) m = pure h (k • m) := by
    simpa only [act, mul_one] using congrArg (h • ·) (balanceOne k m)
  refine ⟨mapFirst, mapSecond, balance, act, ?_⟩
  let rightMul : Hjᵐᵒᵖ →+* AddMonoid.End H :=
    { toFun := fun k => AddMonoidHom.mulRight k.unop.val
      map_zero' := by ext h; change h * 0 = 0; exact mul_zero h
      map_one' := by ext h; change h * 1 = h; exact mul_one h
      map_add' := by intro k l; ext h; change h * (k.unop.val + l.unop.val) = _
                     exact mul_add _ _ _
      map_mul' := by intro k l; ext h; change h * (l.unop.val * k.unop.val) = _
                     exact (mul_assoc _ _ _).symm }
  let rightModule : Module Hjᵐᵒᵖ H := Module.compHom H rightMul
  let FT := Finsupp (H × M) Int
  let gt : H × M → FT := fun p => Finsupp.single p 1
  let KT : AddSubgroup FT := AddSubgroup.closure
    {x | (∃ (h h' : H) (m : M), x = gt (h + h', m) - gt (h, m) - gt (h', m)) ∨
      (∃ (h : H) (m m' : M), x = gt (h, m + m') - gt (h, m) - gt (h, m')) ∨
      (∃ (k : Hj) (h : H) (m : M), x = gt (h * k.val, m) - gt (h, k • m))}
  let T := HasQuotient.Quotient FT KT
  let tau : H × M → T := fun p => QuotientAddGroup.mk' KT (gt p)
  have tensor := BalancedTensorUniversalProperty Hj H M
  dsimp only at tensor
  have tfirst : ∀ h h' m, tau (h + h', m) = tau (h, m) + tau (h', m) := tensor.1.1
  have tsecond : ∀ h m m', tau (h, m + m') = tau (h, m) + tau (h, m') := tensor.1.2.1
  have tbal : ∀ k : Hj, ∀ h m, tau (h * k.val, m) = tau (h, k • m) := tensor.1.2.2
  let onCoeff (m : M) : H →+ T :=
    AddMonoidHom.mk' (fun h => tau (h, m)) (fun h h' => tfirst h h' m)
  let toTensorFree : F →+ T := Finsupp.liftAddHom onCoeff
  have toSingle (h : H) (m : M) : toTensorFree (single m h) = tau (h, m) := by
    change (Finsupp.liftAddHom onCoeff) (Finsupp.single m h) = _
    rw [Finsupp.liftAddHom_apply]
    exact Finsupp.sum_single_index (h := fun x => ⇑(onCoeff x)) (map_zero (onCoeff m))
  have smulSingle (a h : H) (m : M) : a • single m h = single m (a * h) :=
    Finsupp.smul_single a m h
  have kill : K.toAddSubgroup ≤ toTensorFree.ker := by
    intro x hx
    change x ∈ K at hx
    suffices ∀ a : H, toTensorFree (a • x) = 0 by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      intro a
      rcases hm with ⟨m, m', rfl⟩ | ⟨k, m, rfl⟩
      · simp only [smul_sub, smul_add, smulSingle, mul_one, map_sub, map_add]
        rw [toSingle, toSingle, toSingle, tsecond, sub_self]
      · simp only [smul_sub, smulSingle, mul_one, map_sub]
        rw [toSingle, toSingle, tbal, sub_self]
    | zero => intro a; rw [smul_zero, map_zero]
    | add x y hx hy ihx ihy => intro a; rw [smul_add, map_add, ihx, ihy, add_zero]
    | smul b x hx ih => intro a; rw [smul_smul]; exact ih (a * b)
  let toTensor : I →+ T := QuotientAddGroup.lift K.toAddSubgroup toTensorFree kill
  have toPure (h : H) (m : M) : toTensor (pure h m) = tau (h, m) := toSingle h m
  obtain ⟨fromTensor, fromPure, -⟩ := (tensor.2 I).1
    ⟨fun p => pure p.1 p.2, mapFirst, mapSecond, fun k h m => balance h k m⟩
  change ∀ h m, fromTensor (tau (h, m)) = pure h m at fromPure
  have onto : Function.Surjective fromTensor := by
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨ua, hua⟩ := ha
      obtain ⟨ub, hub⟩ := hb
      exact ⟨ua + ub, by rw [map_add, map_add, hua, hub]⟩
    | single m h => exact ⟨tau (h, m), fromPure h m⟩
  intro A instA b bfirst bsecond bbal
  have target : ∃! lift : T →+ A, ∀ h m, lift (tau (h, m)) = b h m :=
    ((BalancedTensorUniversalProperty Hj H M).2 A).1
      ⟨fun p => b p.1 p.2, bfirst, bsecond, fun k h m => bbal h k m⟩
  obtain ⟨lift, liftPure, unique⟩ := target
  refine ⟨lift.comp toTensor, fun h m => ?_, ?_⟩
  · change lift (toTensor (pure h m)) = _
    rw [toPure, liftPure]
  · intro other hother
    apply AddMonoidHom.ext
    intro y
    obtain ⟨z, rfl⟩ := onto y
    have h₁ : other.comp fromTensor = lift := unique _ (fun h m => by
      change other (fromTensor (tau (h, m))) = _
      rw [fromPure, hother])
    have h₂ : (lift.comp toTensor).comp fromTensor = lift := unique _ (fun h m => by
      change lift (toTensor (fromTensor (tau (h, m)))) = _
      rw [fromPure, toPure, liftPure])
    exact DFunLike.congr_fun (h₁.trans h₂.symm) z

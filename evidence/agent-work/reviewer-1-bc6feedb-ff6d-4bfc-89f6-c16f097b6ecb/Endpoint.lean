import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def ReviewedTypedHeckeCurlEvaluation : Prop :=
  ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun i => ((q : R) ^ 2) ^ i)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      IsUnit QP →
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let samePart : Fin m → Fin m → Prop :=
        fun u v => (Fin.val u < r ↔ Fin.val v < r)
      let J : Set (Fin (m - 1)) := {i |
        samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
      let B := TauCeti.TypeAHeckeAlgebra.parabolic q J
      let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum
        (q := q) cs I (-(↑(q⁻¹) : R))
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let D := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred D := Classical.decPred D
      let DJ := Finset.filter D (Finset.univ : Finset W)
      let Z := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
      let F := Finsupp (H × H) Int
      let gen : H × H → F := fun p => Finsupp.single p 1
      let K : AddSubgroup F := AddSubgroup.closure
        {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
          (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
          (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
      let Tensor := HasQuotient.Quotient F K
      let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' K (gen (u, v))
      let omega := Finset.sum DJ (fun d => pure (Tw d) (Tw (d⁻¹)))
      ∃ (left : H →+* AddMonoid.End Tensor)
        (right : MulOpposite H →+* AddMonoid.End Tensor),
        (∀ h u v, left h (pure u v) = pure (h * u) v) ∧
        (∀ h u v, right (MulOpposite.op h) (pure u v) = pure u (v * h)) ∧
        (∀ h k, Commute (left h) (right (MulOpposite.op k))) ∧
        (∀ h, left h omega = right (MulOpposite.op h) omega) ∧
        ∃ (cup : AddMonoidHom H Tensor) (coupon : AddMonoid.End Tensor)
          (cap : AddMonoidHom Tensor H),
          (∀ h, cup h = left h omega) ∧
          (∀ u v, coupon (pure u v) = pure (u * a) v) ∧
          (∀ u v, cap (pure u v) = u * v) ∧
          (∀ h k, cup (h * k) = left h (cup k) ∧
            cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
          (∀ h x, coupon (left h x) = left h (coupon x) ∧
            coupon (right (MulOpposite.op h) x) = right (MulOpposite.op h) (coupon x)) ∧
          (∀ h x, cap (left h x) = h * cap x ∧
            cap (right (MulOpposite.op h) x) = cap x * h) ∧
          AddMonoidHom.comp cap (AddMonoidHom.comp coupon cup) = AddMonoidHom.mulRight Z

#print axioms ReviewedTypedHeckeCurlEvaluation

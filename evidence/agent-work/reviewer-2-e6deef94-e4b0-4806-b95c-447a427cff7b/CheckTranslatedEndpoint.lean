import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Algebra.Module.LinearMap.Defs
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option autoImplicit false

noncomputable def ReviewedClosedMackeyComponentEvaluation : Prop :=
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let blocks := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
      let parts := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let J := TauCeti.fiberSubgroup part
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let JIndices : Set (Fin (m - 1)) := {i |
        (Fin.val (TauCeti.BraidGroup.strand i) < r ↔
          Fin.val (TauCeti.BraidGroup.strandSucc i) < r)}
      let B := TauCeti.TypeAHeckeAlgebra.parabolic q JIndices
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype P := Fintype.ofFinite P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum
        (q := q) cs I (-(↑(q⁻¹) : R))
      let D := CoxeterSystem.IsMinimalCosetRep cs JIndices
      letI : DecidablePred D := Classical.decPred D
      let DJ := Finset.filter D (Finset.univ : Finset W)
      let Z := Finset.sum DJ (fun w => Tw w * a * Tw (w⁻¹))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      letI : Finite Counts := Finite.of_injective
        (fun α : Counts => fun i : Fin r =>
          (⟨α.val i, Nat.lt_succ_of_le (α.property.1 i)⟩ : Fin (k i + 1)))
        (fun _ _ h => Subtype.ext (funext (fun i =>
          congrArg Fin.val (congrFun h i))))
      letI : Fintype Counts := Fintype.ofFinite Counts
      let transversal : Counts := ⟨fun _ => 1, fun i => Nat.succ_le_of_lt (hk i), by
        simp⟩
      let selected := fun (α : Counts) (i : Fin r) =>
        Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (blocks i)
      let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
        DoubleCoset.mk P J
      letI : DecidableEq (DoubleCoset.Quotient (P : Set W) (J : Set W)) :=
        Classical.decEq _
      let F := Finsupp (H × H) Int
      let gen : H × H → F := fun p => Finsupp.single p 1
      let rels : AddSubgroup F := AddSubgroup.closure
        {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
          (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
          (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
      let Tensor := HasQuotient.Quotient F rels
      let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' rels (gen (u, v))
      let omega := Finset.sum DJ (fun w => pure (Tw w) (Tw (w⁻¹)))
      ∃ d : Counts → W,
        (∀ α : Counts,
          (∀ j : Fin 2, StrictMonoOn (d α) (parts j : Set (Fin m))) ∧
          (∀ i : Fin r,
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 0) = selected α i ∧
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 1) =
              blocks i \ selected α i)) ∧
        let Γ := IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs (d transversal))
        let X := e * (Γ : H) * a * (↑(Γ⁻¹) : H) * e
        let project := fun α : Counts =>
          Module.Basis.constr (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
            (fun w => if doubleCoset w = doubleCoset (d α) then Tw w else 0)
        let partialNorm := fun α : Counts =>
          Finset.sum (Finset.filter (fun w => doubleCoset w = doubleCoset (d α)) DJ)
            (fun w => e * Tw w * a * Tw (w⁻¹) * e)
        let eCoupon := LinearMap.mulRight H e
        ∃ (left : H →+* AddMonoid.End Tensor)
          (right : MulOpposite H →+* AddMonoid.End Tensor)
          (cup : AddMonoidHom H Tensor)
          (projectFirst : Counts → AddMonoid.End Tensor)
          (insert : AddMonoid.End Tensor)
          (cap : AddMonoidHom Tensor H)
          (component : Counts → LinearMap (RingHom.id H) H H),
          (∀ (h u v : H), left h (pure u v) = pure (h * u) v) ∧
          (∀ (h u v : H), right (MulOpposite.op h) (pure u v) = pure u (v * h)) ∧
          (∀ h k : H, Commute (left h) (right (MulOpposite.op k))) ∧
          (∀ h : H, cup h = left h omega) ∧
          (∀ h k : H,
            cup (h * k) = left h (cup k) ∧
            cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
          (∀ (α : Counts) (u v : H),
            projectFirst α (pure u v) = pure (project α u) v) ∧
          (∀ u v : H, insert (pure u v) = pure (u * a) v) ∧
          (∀ u v : H, cap (pure u v) = u * v) ∧
          (∀ (h : H) (x : Tensor),
            insert (left h x) = left h (insert x) ∧
            insert (right (MulOpposite.op h) x) = right (MulOpposite.op h) (insert x)) ∧
          (∀ (h : H) (x : Tensor),
            cap (left h x) = h * cap x ∧
            cap (right (MulOpposite.op h) x) = cap x * h) ∧
          (∀ (α : Counts) (h : H),
            component α h = eCoupon (cap (insert (left (eCoupon h) (projectFirst α (cup 1)))))) ∧
          (∀ α : Counts, component α = LinearMap.mulRight H (partialNorm α)) ∧
          LinearMap.mulRight H (e * Z * e) = Finset.sum Finset.univ component ∧
          Finset.sum Finset.univ component = β • LinearMap.mulRight H X

#print axioms ReviewedClosedMackeyComponentEvaluation

import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

universe u v w z

def translatedEndpoint : Prop :=
  ∀ (R : Type*) (M : Type*) (N : Type*) [Ring R]
  [AddCommGroup M] [AddCommGroup N] [Module (MulOpposite R) M] [Module R N],
  let F := Finsupp (Prod M N) Int
  let gen : Prod M N → F := fun p => Finsupp.single p 1
  let H : AddSubgroup F := AddSubgroup.closure
    { x | (∃ (m m' : M) (n : N),
        x = gen (m + m', n) - gen (m, n) - gen (m', n)) ∨
      (∃ (m : M) (n n' : N),
        x = gen (m, n + n') - gen (m, n) - gen (m, n')) ∨
      (∃ (r : R) (m : M) (n : N),
        x = gen (MulOpposite.op r • m, n) - gen (m, r • n)) }
  let T := HasQuotient.Quotient F H
  let τ : Prod M N → T := fun p => QuotientAddGroup.mk' H (gen p)
  ((∀ (m m' : M) (n : N), τ (m + m', n) = τ (m, n) + τ (m', n)) ∧
    (∀ (m : M) (n n' : N), τ (m, n + n') = τ (m, n) + τ (m, n')) ∧
    (∀ (r : R) (m : M) (n : N), τ (MulOpposite.op r • m, n) = τ (m, r • n))) ∧
  (∀ (A : Type*) [AddCommGroup A],
    let Bal := { b : Prod M N → A //
      (∀ (m m' : M) (n : N), b (m + m', n) = b (m, n) + b (m', n)) ∧
      (∀ (m : M) (n n' : N), b (m, n + n') = b (m, n) + b (m, n')) ∧
      (∀ (r : R) (m : M) (n : N), b (MulOpposite.op r • m, n) = b (m, r • n)) }
    (∀ b : Bal, ∃! lift : AddMonoidHom T A, ∀ m n, lift (τ (m, n)) = b.val (m, n)) ∧
    (∃ e : Equiv (AddMonoidHom T A) Bal, ∀ f p, (e f).val p = f (τ p)))

def ownerEndpoint : Prop :=
  ∀ (R : Type u) (M : Type v) (N : Type w) [Ring R]
  [AddCommGroup M] [AddCommGroup N] [Module (MulOpposite R) M] [Module R N],
  let F := Finsupp (Prod M N) Int
  let gen : Prod M N → F := fun p => Finsupp.single p 1
  let H : AddSubgroup F := AddSubgroup.closure
    { x | (∃ (m m' : M) (n : N),
        x = gen (m + m', n) - gen (m, n) - gen (m', n)) ∨
      (∃ (m : M) (n n' : N),
        x = gen (m, n + n') - gen (m, n) - gen (m, n')) ∨
      (∃ (r : R) (m : M) (n : N),
        x = gen (MulOpposite.op r • m, n) - gen (m, r • n)) }
  let T := HasQuotient.Quotient F H
  let τ : Prod M N → T := fun p => QuotientAddGroup.mk' H (gen p)
  ((∀ (m m' : M) (n : N), τ (m + m', n) = τ (m, n) + τ (m', n)) ∧
    (∀ (m : M) (n n' : N), τ (m, n + n') = τ (m, n) + τ (m, n')) ∧
    (∀ (r : R) (m : M) (n : N), τ (MulOpposite.op r • m, n) = τ (m, r • n))) ∧
  (∀ (A : Type z) [AddCommGroup A],
    let Bal := { b : Prod M N → A //
      (∀ (m m' : M) (n : N), b (m + m', n) = b (m, n) + b (m', n)) ∧
      (∀ (m : M) (n n' : N), b (m, n + n') = b (m, n) + b (m, n')) ∧
      (∀ (r : R) (m : M) (n : N), b (MulOpposite.op r • m, n) = b (m, r • n)) }
    (∀ b : Bal, ∃! lift : AddMonoidHom T A, ∀ m n, lift (τ (m, n)) = b.val (m, n)) ∧
    (∃ e : Equiv (AddMonoidHom T A) Bal, ∀ f p, (e f).val p = f (τ p)))

example : @translatedEndpoint.{u, v, w, z} = @ownerEndpoint.{u, v, w, z} := rfl

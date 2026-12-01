import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.GroupTheory.Coxeter.Matsumoto
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Finsupp.Defs

section
set_option linter.unusedVariables false
variable (parabolicHecke_respectsRelations : ∀ (S : Type _) (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let WJ := CoxeterSystem.parabolic cs J
  let Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  let Hrestricted := RingQuot relJ
  let Trestricted : JType → Hrestricted := fun j =>
    RingQuot.mkAlgHom R relJ (FreeAlgebra.ι R j)
  let generators : Set H := Set.range (fun j : JType => T j.val)
  let parabolicBasisVectors : Set H := Set.range (fun u : WJ => Tw u.val)
  let DR := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (CoxeterSystem.simple cs j.val * d)}
  let DL := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (d * CoxeterSystem.simple cs j.val)}
  let onFree : FreeAlgebra R JType →ₐ[R] H :=
    FreeAlgebra.lift R (fun j : JType => T j.val)
  ∀ x y : FreeAlgebra R JType, relJ x y → onFree x = onFree y)
include parabolicHecke_respectsRelations
variable (parabolicHecke_structure : ∀ (S : Type _) (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let WJ := CoxeterSystem.parabolic cs J
  let Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  let Hrestricted := RingQuot relJ
  let Trestricted : JType → Hrestricted := fun j =>
    RingQuot.mkAlgHom R relJ (FreeAlgebra.ι R j)
  let generators : Set H := Set.range (fun j : JType => T j.val)
  let parabolicBasisVectors : Set H := Set.range (fun u : WJ => Tw u.val)
  let DR := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (CoxeterSystem.simple cs j.val * d)}
  let DL := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (d * CoxeterSystem.simple cs j.val)}
  ∀ (embedding : Hrestricted →ₐ[R] H),
  (∀ j : JType, embedding (Trestricted j) = T j.val) →
  let Hj := AlgHom.range embedding
  (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (letI : Module Hj H := Module.compHom H (AlgHom.toRingHom (Subalgebra.val Hj))
       ∃ basis : Module.Basis DR Hj H, ∀ d : DR, basis d = Tw d.val) ∧
      (letI : Module (MulOpposite Hj) H :=
         Module.compHom H (RingHom.op (AlgHom.toRingHom (Subalgebra.val Hj)))
       ∃ basis : Module.Basis DL (MulOpposite Hj) H, ∀ d : DL, basis d = Tw d.val)
  ))
include parabolicHecke_structure
variable (parabolicHecke_balancedInduction : ∀ {R H : Type _} [CommRing R] [Ring H] [Algebra R H] (Hj : Subalgebra R H) (M : Type _) [AddCommGroup M] [Module Hj M],
  let F := Finsupp M H
  let single : M → H → F := fun m h => Finsupp.single m h
  let relationsM : Set F := {x |
    (∃ m m' : M, x = single (m + m') 1 - (single m 1 + single m' 1)) ∨
    (∃ (k : Hj) (m : M), x = single m k.val - single (k • m) 1)}
  let K : Submodule H F := Submodule.span H relationsM
  let I := HasQuotient.Quotient F K
  let pure : H → M → I := fun h m => Submodule.mkQ K (single m h)
  (
      (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
      (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
      (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
      (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
      (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
        (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
        (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
        (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
        ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m)
  ))
include parabolicHecke_balancedInduction

noncomputable def ParabolicHeckeSubalgebra :
∀ (S : Type _) [Finite S] (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let WJ := CoxeterSystem.parabolic cs J
  let Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  let Hrestricted := RingQuot relJ
  let Trestricted : JType → Hrestricted := fun j =>
    RingQuot.mkAlgHom R relJ (FreeAlgebra.ι R j)
  let generators : Set H := Set.range (fun j : JType => T j.val)
  let parabolicBasisVectors : Set H := Set.range (fun u : WJ => Tw u.val)
  let DR := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (CoxeterSystem.simple cs j.val * d)}
  let DL := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (d * CoxeterSystem.simple cs j.val)}
  Σ Hj : Subalgebra R H, Σ embedding : Hrestricted →ₐ[R] H,
    PProd
    (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (letI : Module Hj H := Module.compHom H (AlgHom.toRingHom (Subalgebra.val Hj))
       ∃ basis : Module.Basis DR Hj H, ∀ d : DR, basis d = Tw d.val) ∧
      (letI : Module (MulOpposite Hj) H :=
         Module.compHom H (RingHom.op (AlgHom.toRingHom (Subalgebra.val Hj)))
       ∃ basis : Module.Basis DL (MulOpposite Hj) H, ∀ d : DL, basis d = Tw d.val)
    )
    ((∀ (M : Type _) [AddCommGroup M] [Module Hj M],
  Σ I : Type _, Σ addI : AddCommGroup I,
    letI : AddCommGroup I := addI
    Σ actI : Module H I,
      letI : Module H I := actI
      { pure : H → M → I //
        (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
        (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
        (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
        (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
        (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
          (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
          (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
          (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
          ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) }) × (∀ (N : Type _) [AddCommGroup N] [Module H N],
  letI : Module R N := Module.compHom N (algebraMap R H)
  Σ actN : Module Hj N,
    letI : Module Hj N := actN
    PLift ((∀ (k : Hj) (n : N), k • n = k.val • n) ∧
      (∀ (r : R) (n : N), (algebraMap R Hj r) • n = r • n)))) :=
by
  trace "starting"
  intro S finiteS matrix J oddClasses components R exponent v vInv relations rel H T W cs WJ Tw
    JType matrixJ relJ Hrestricted Trestricted generators parabolicBasisVectors DR DL
  trace "introduced"
  classical
  trace "building induction"
  let induction : ∀ {R H : Type _} [CommRing R] [Ring H] [Algebra R H]
      (Hj : Subalgebra R H),
      ∀ (M : Type _) [AddCommGroup M] [Module Hj M],
        Σ I : Type _, Σ addI : AddCommGroup I,
          letI : AddCommGroup I := addI
          Σ actI : Module H I,
            letI : Module H I := actI
            { pure : H → M → I //
              (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
              (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
              (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
              (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
              (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
                (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
                (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
                (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
                ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) } := by
    intro R H ringR ringH alg Hj M addM modM
    let F := Finsupp M H
    let single : M → H → F := fun m h => Finsupp.single m h
    let relationsM : Set F := {x |
      (∃ m m' : M, x = single (m + m') 1 - (single m 1 + single m' 1)) ∨
      (∃ (k : Hj) (m : M), x = single m k.val - single (k • m) 1)}
    let K : Submodule H F := Submodule.span H relationsM
    let I := HasQuotient.Quotient F K
    let pure : H → M → I := fun h m => Submodule.mkQ K (single m h)
    refine ⟨I, inferInstance, inferInstance, pure, ?_⟩
    exact show (
      (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
      (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
      (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
      (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
      (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
        (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
        (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
        (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
        ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m)
    ) from parabolicHecke_balancedInduction Hj M
  trace "building restriction"
  let restriction : ∀ {R H : Type _} [CommRing R] [Ring H] [Algebra R H]
      (Hj : Subalgebra R H),
      ∀ (N : Type _) [AddCommGroup N] [Module H N],
        letI : Module R N := Module.compHom N (algebraMap R H)
        Σ actN : Module Hj N,
          letI : Module Hj N := actN
          PLift ((∀ (k : Hj) (n : N), k • n = k.val • n) ∧
            (∀ (r : R) (n : N), (algebraMap R Hj r) • n = r • n)) := by
    intro R H ringR ringH alg Hj N addN modN
    letI : Module Hj N := Module.compHom N (AlgHom.toRingHom (Subalgebra.val Hj))
    exact ⟨inferInstance, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  trace "constructing lift"
  let onFree : FreeAlgebra R JType →ₐ[R] H :=
    FreeAlgebra.lift R (fun j : JType => T j.val)
  let respects : ∀ x y : FreeAlgebra R JType, relJ x y → onFree x = onFree y :=
    show ∀ x y : FreeAlgebra R JType, relJ x y → onFree x = onFree y from
      parabolicHecke_respectsRelations S matrix J
  let embedding : Hrestricted →ₐ[R] H :=
    RingQuot.liftAlgHom R ⟨onFree, fun {x y} h => respects x y h⟩
  trace "generator formula"
  let mapGenerators : ∀ j : JType, embedding (Trestricted j) = T j.val := by
    intro j
    calc
      embedding (Trestricted j) = onFree (FreeAlgebra.ι R j) :=
        RingQuot.liftAlgHom_mkAlgHom_apply R onFree (fun {x y} h => respects x y h)
          (FreeAlgebra.ι R j)
      _ = T j.val := FreeAlgebra.lift_ι_apply (fun k : JType => T k.val) j
  let Hj := AlgHom.range embedding
  trace "assembling structure proof"
  let structureProof := show (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (letI : Module Hj H := Module.compHom H (AlgHom.toRingHom (Subalgebra.val Hj))
       ∃ basis : Module.Basis DR Hj H, ∀ d : DR, basis d = Tw d.val) ∧
      (letI : Module (MulOpposite Hj) H :=
         Module.compHom H (RingHom.op (AlgHom.toRingHom (Subalgebra.val Hj)))
       ∃ basis : Module.Basis DL (MulOpposite Hj) H, ∀ d : DL, basis d = Tw d.val)
    ) from by
      trace "inside proof"
      have p := parabolicHecke_structure S matrix J
      trace "base arguments"
      have q := p embedding
      trace "embedding"
      have t := q mapGenerators
      trace "generator equality"
      refine And.intro ?_ ?_
      · trace "conjunct 1"
        exact t.1
      refine And.intro ?_ ?_
      · trace "conjunct 2"
        exact t.2.1
      refine And.intro ?_ ?_
      · trace "conjunct 3"
        exact t.2.2.1
      refine And.intro ?_ ?_
      · trace "conjunct 4"
        exact t.2.2.2.1
      refine And.intro ?_ ?_
      · trace "conjunct 5"
        exact t.2.2.2.2.1
      refine And.intro ?_ ?_
      · trace "conjunct 6"
        exact t.2.2.2.2.2.1
      refine And.intro ?_ ?_
      · trace "conjunct 7"
        exact t.2.2.2.2.2.2.1
      refine And.intro ?_ ?_
      · trace "conjunct 8"
        exact t.2.2.2.2.2.2.2.1
      refine And.intro ?_ ?_
      · trace "conjunct 9"
        exact t.2.2.2.2.2.2.2.2.1
      trace "conjunct 10"
      exact t.2.2.2.2.2.2.2.2.2
  trace "final constructor"
  refine ⟨Hj, embedding, PProd.mk ?_ (Prod.mk ?_ ?_)⟩
  trace "structure proof goal"
  · exact structureProof
  trace "induction goal"
  · exact induction Hj
  trace "restriction goal"
  · exact restriction Hj

end

#print axioms ParabolicHeckeSubalgebra

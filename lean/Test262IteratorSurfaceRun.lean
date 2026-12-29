import Test262IteratorSurfaceConstruct

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorSurface
open Objects
open IteratorShape (construct functionProto)
open IteratorPlan (iterCtor)

inductive Before where
  | none
  | functionProto
  | direct (t : Target) (c : Claim)
  deriving Repr, Lean.ToExpr

def before : Before → Bool
  | .none => true
  | .functionProto =>
    match Lineage.direct intrinsic iterCtor with
    | some (.normal (.object i),_) => i == functionProto
    | _ => false
  | .direct t c => probe intrinsic t.id c

def Precedes : Before → Prop
  | .none => True
  | .functionProto =>
    Lineage.direct intrinsic iterCtor = some (.normal (.object functionProto),intrinsic)
  | .direct t c => Resolved t ∧ Observed intrinsic t.id c

theorem previous {b} (ok : before b = true) : Precedes b := by
  cases b with
  | none => trivial
  | functionProto => exact roots.2.2.2
  | direct t c => exact ⟨resolved _,observation ok⟩

inductive Program where
  | reflect (pre : Before) (t : Target) (field : Values.Text) (cs : List Claim)
  | typeof (expected : Values.Text)
  | subclass (expected : Bool)
  | throws (isNew isTypeError : Bool)
  deriving Repr, Lean.ToExpr

def check : Program → Bool
  | .reflect pre t name cs => before pre && test t name cs
  | .typeof s => Properties.same (kind (.object iterCtor)) (.primitive (.text s))
  | .subclass b => (derived b).isSome
  | .throws isNew right => right &&
    match construct intrinsic (target isNew) with
    | some (.typeError,_) => true
    | _ => false

def Verified : Program → Prop
  | .reflect pre t name cs => Precedes pre ∧ Checked t name cs
  | .typeof s => Resolved .ctor ∧ callable iterCtor = true ∧
      kind (.object iterCtor) = .primitive (.text s)
  | .subclass b => Derived b
  | .throws isNew right => right = true ∧ Resolved .ctor ∧
      construct intrinsic (target isNew) = some (.typeError,intrinsic)

theorem verified {p : Program} (accepted : check p = true) : Verified p := by
  cases p with
  | reflect pre t name cs =>
    obtain ⟨head,fields⟩ := Bool.and_eq_true_iff.mp accepted
    exact ⟨previous head,checked fields⟩
  | typeof s => exact ⟨resolved _,rfl,(Properties.same_iff _ _).mp accepted⟩
  | subclass b =>
    cases done : derived b with
    | none => rw [check,done] at accepted; cases accepted
    | some t => exact derived_instance done
  | throws isNew right =>
    exact ⟨(Bool.and_eq_true_iff.mp accepted).1,resolved _,direct_error _⟩

end JsProof.Test262.IteratorSurface

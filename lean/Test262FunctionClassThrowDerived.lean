import Test262FunctionClassThrowDefault
import Test262ClassReturnConstruct

/-! The foreign derived class has Object as its base and performs
no super call. Its return or fall-through is evaluated while the
callee is active. Return validation and the final GetThisBinding
are performed after the caller has been resumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.FunctionClassThrow
open Objects ErrorRealm
open Values (Text)
open Classes.Derived
open ConstructorStage (Returned determined after_pop)

inductive Body where
  | empty
  | give (v : Values.Datum)
  deriving Lean.ToExpr

def Body.code : Body → Constructor
  | .empty => ⟨none,[]⟩
  | .give v => ⟨none,[.perform (.returns (.literal v))]⟩

def Body.ast (b : Body) : Definition :=
  ⟨"C",true,some {name := some "Object"},none,some b.code⟩

def Body.result : Body → Exit
  | .empty => .normal
  | .give v => .returned (.primitive v)

def Body.trail (s : State) : Body → State
  | .empty => s.note .enter
  | .give _ => (s.note .enter).note .returns

def Body.tag : Body → ErrorRealm.Tag
  | .empty | .give .undef => .referenceError
  | .give _ => .typeError

def reason : ErrorRealm.Tag → Why
  | .referenceError => .uninitialized
  | .typeError => .primitive

def scope (named : Bool) : State :=
  let (child,env) := install intrinsic (if named then some "C" else none)
    objectConstructor (some objectPrototype)
  {env,child,parent := some ⟨objectConstructor,objectPrototype,[]⟩}

theorem derives (named : Bool) :
    (scope named).env.h.node (scope named).child.ctor = some (ctor objectConstructor 5) ∧
    (scope named).env.h.node (scope named).child.proto = some (proto (some objectPrototype) 4) ∧
    (scope named).self = none := by
  cases named <;> exact ⟨rfl,rfl,rfl⟩

theorem return_value (b : Body) :
    finish none b.result = .exception (reason b.tag) := by
  cases b with
  | empty => exact no_binding.1
  | give v =>
    cases v <;> first | exact no_binding.2 | exact bad_primitive _ (by intro eq;cases eq)

theorem entered (named : Bool) (b : Body) :
    Reaches b.ast ((scope named).note .enter) b.code.steps
      (b.result,b.trail (scope named)) := by
  cases b with
  | empty => exact .done
  | give v => exact .returned rfl

theorem unbound (named : Bool) (b : Body) :
    (b.trail (scope named)).self = none := by
  cases b <;> rfl

theorem executes (named : Bool) (b : Body) :
    Constructed b.ast (scope named) "C" (.exception (reason b.tag))
      (b.trail (scope named)) := by
  rw [← return_value b]
  have endValue : finish none b.result = finish (b.trail (scope named)).self b.result := by
    rw [unbound]
  rw [endValue]
  exact .body rfl rfl (by cases b <;> rfl) (entered named b)

def validation (f : Origin) (k : ErrorRealm.Tag) : List ConstructorStage.Event :=
  [.push f,.pop,.reject k]

structure DerivedCall (f : Origin) (named : Bool) (b : Body) (e : Fault) : Prop where
  base : (scope named).env.h.node (scope named).child.ctor = some (ctor objectConstructor 5)
  body : Reaches b.ast ((scope named).note .enter) b.code.steps (b.result,b.trail (scope named))
  receiver : (b.trail (scope named)).self = none
  completion : Constructed b.ast (scope named) "C" (.exception (reason b.tag))
    (b.trail (scope named))
  restored : Returned .caller (validation f b.tag) e

theorem derived_call (f : Origin) (named : Bool) (b : Body) :
    DerivedCall f named b ⟨.caller,b.tag⟩ :=
  ⟨(derives named).1,entered ..,unbound ..,executes ..,after_pop ..⟩

theorem derived_locality (run : DerivedCall f named b e) :
    e = ⟨.caller,b.tag⟩ := determined run.restored (derived_call f named b).restored

theorem derived_cannot_catch_foreign (run : DerivedCall f named b e) :
    ¬ Catch e ⟨.other,b.tag⟩ := by
  rw [derived_locality run]
  exact wrong_realm (by intro eq;cases eq) _

end JsProof.Test262.FunctionClassThrow

import Test262ForwardActivation

/-! An anonymous ordinary function has a simple parameter list and one
immediate caller. The wrapper can update and delete argument entries,
then forward the same arguments object by Array.prototype.method.call.
The caller may retain that object in an existing outer binding. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ForwardScripts
open Objects

theorem safe_local {s : String} (ok : FrameScripts.variableName s = true) :
    JsProof.Test262.Realm.scriptNames.contains s = false ∧
    CallbackScripts.callbackName s = false ∧ s ≠ "foo" := by
  rw [FrameScripts.variableName,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨callback,ctor⟩,known⟩ := ok
  refine ⟨JsProof.Test262.Realm.not_global known,?_,?_⟩
  · cases value : CallbackScripts.callbackName s with
    | false => rfl
    | true => rw [value] at callback; cases callback
  · intro eq
    rw [eq] at ctor
    cases ctor

theorem global_reserved {s : String} (known : JsProof.Test262.Realm.scriptNames.contains s = true) :
    FrameScripts.variableName s = false := by
  cases ok : FrameScripts.variableName s with
  | false => rfl
  | true => rw [(safe_local ok).1] at known; cases known

theorem shadows (name : String) (params : List String) (vs : List V) :
    CallbackScripts.parameter name (name :: params) vs = some (vs.head?.getD .undef) := by
  rw [CallbackScripts.parameter,ite_eq_left rfl]

inductive Operand where
  | scalar (value : SearchScripts.Scalar)
  | parameter (name : String)
  | outer (name : String)
  | argument (index : Nat)
  deriving Lean.ToExpr, Repr

inductive Method where
  | callback (method : ArrayCallback.Method) (name : String) (extra : Option Operand)
  | search (method : ArraySearch.Method) (needle : Operand)
  deriving Lean.ToExpr, Repr

inductive Observation where
  | value
  | negated
  | equals (expected : SearchScripts.Scalar)
  | length (expected : Nat)
  deriving Lean.ToExpr, Repr

structure Part where
  call : Method
  observe : Observation := .value
  deriving Lean.ToExpr, Repr

inductive Return where
  | expression (first : Part) (rest : List Part)
  | sequence (first : Method) (readOuter : Option String)
  deriving Lean.ToExpr, Repr

inductive Caller where
  | discard
  | bind (name : String)
  | truth
  | same (negate : Bool) (expected : SearchScripts.Scalar)
  deriving Lean.ToExpr, Repr

structure Wrapper where
  name : String
  activation : ArgumentScripts.Program
  capture : Option String
  result : Return
  deriving Lean.ToExpr, Repr

structure Script where
  before : List FrameScripts.Statement
  wrapper : Wrapper
  caller : Caller
  after : List FrameScripts.Statement
  deriving Lean.ToExpr, Repr

end JsProof.Test262.ForwardScripts

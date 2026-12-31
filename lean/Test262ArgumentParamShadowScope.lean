import Test262ArgumentParamShadowOrigin

/-! The var environment takes its initial value from the parameter bindings before executing the optional initializer. Rebinding the local leaves the captured record intact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentParamShadow
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ParameterScope (Closure Region Chain parameters variables)

def createdVars (id : ObjectId) : Option Activation := do
  let p := params id
  let .value obj ← Defaults.lookup "arguments" p | none
  return ⟨p,[("arguments",.value obj)]⟩

def scope (id : ObjectId) (x : V) : Activation :=
  ⟨params id,[("arguments",.value x)]⟩

def assign (a : Activation) (v : V) : Option Activation := do
  let .value _ ← Defaults.lookup "arguments" a.body | none
  return {a with body:=[("arguments",.value v)]}

def load (a : Activation) : Option V := do
  let .value v ← lookup a "arguments" variables | none
  return v

def invoke (a : Activation) : Option V := do
  let .arrow fn ← lookup a "h" variables | none
  let .value v ← lookup a fn.name fn.outer | none
  return v

theorem copied (id : ObjectId) : createdVars id = some (scope id (.object id)) := rfl

theorem rebound (id : ObjectId) (x v : V) :
    assign (scope id x) v = some (scope id v) := rfl

theorem lexical (id : ObjectId) (v : V) :
    Resolution (scope id v) "arguments" variables .variable (.value v) ∧
    Resolution (scope id v) "h" variables .parameter (.arrow captured) ∧
    Resolution (scope id v) captured.name captured.outer .parameter (.value (.object id)) :=
  ⟨.here rfl,.parent rfl (.here rfl),.here rfl⟩

theorem returned (id : ObjectId) (v : V) :
    load (scope id v) = some v ∧ invoke (scope id v) = some (.object id) :=
  ⟨rfl,rfl⟩

theorem diverge (id : ObjectId) (x : V) (v : Datum) :
    ∃ t, assign (scope id x) (.primitive v) = some t ∧
      load t = some (.primitive v) ∧ invoke t = some (.object id) ∧ load t ≠ invoke t :=
  ⟨_,rebound _ _ _,rfl,rfl,by intro eq;cases eq⟩

end JsProof.Test262.ArgumentParamShadow

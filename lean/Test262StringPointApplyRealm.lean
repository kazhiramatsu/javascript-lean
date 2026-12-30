import Test262StringCreationRealm
import Test262StringCodesRealm
import Test262OwnCheckRules

/-! The built-in codePointAt has its own length and inherits call
and apply. A separate inherited propertyIsEnumerable queries the
actual descriptor on String.prototype, not the method object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringPointApply
open Objects
open StringScripts (World State getter Argument)
open PrimitiveHome (key)
open Values (Datum Text)

def method := StringCalls.Method.position (.one .codePointAt)
def callId := 37
def applyId := 38
def enumId := 39
def typeId := 40

def initial : World :=
  let h := StringCreation.initial
  let o := (h.node 0).getD {}
  let g := (h.node 36).getD {}
  let f := GeneratorMeta.fn 0 "" 0 [
    (key "call",BoxedBrand.link callId),(key "apply",BoxedBrand.link applyId)]
  let t := h.setNode 0 (o.put (key "propertyIsEnumerable") (BoxedBrand.link enumId))
  let u := (t.setNode 34 f).setNode method.id (GeneratorMeta.fn 34 method.name method.arity)
  let v := u.setNode 36 (g.put (key "TypeError") (BoxedBrand.link typeId))
  {v with nodes := v.nodes ++ [GeneratorMeta.fn 34 "call" 1,GeneratorMeta.fn 34 "apply" 2,
    GeneratorMeta.fn 34 "propertyIsEnumerable" 1,GeneratorMeta.fn 34 "TypeError" 1]}

def proto (h : World) := do
  let u ← StringCodes.ref h 36 (key "String") 35
  StringCodes.ref u 35 (key "prototype") StringCalls.origin

def Prototype (h t : World) : Prop :=
  ∃ u, Get getter h 36 (key "String") (.object 36) 3 (.normal (.object 35),u) ∧
    Get getter u 35 (key "prototype") (.object 35) 3 (.normal (.object StringCalls.origin),t)

theorem prototype (ok : proto h = some t) : Prototype h t := by
  obtain ⟨u,first,second⟩ := Assign.bind_some_iff.mp ok
  exact ⟨u,StringCodes.referenced first,StringCodes.referenced second⟩

def select (h : World) := do
  let t ← proto h
  StringCodes.ref t StringCalls.origin method.key method.id

def Selected (h t : World) : Prop :=
  ∃ u, Prototype h u ∧ Get getter u StringCalls.origin method.key (.object StringCalls.origin)
    3 (.normal method.value,t)

theorem selected (ok : select h = some t) : Selected h t := by
  obtain ⟨u,first,second⟩ := Assign.bind_some_iff.mp ok
  exact ⟨u,prototype first,StringCodes.referenced second⟩

def visible (i : ObjectId) (k : Key) :=
  decide (i = StringCalls.origin ∧ k = method.key)

def enumerable (h : World) := do
  let t ← proto h
  let u ← StringCodes.ref t StringCalls.origin (key "propertyIsEnumerable") enumId
  OwnCheck.Probe.run StringCalls.ops.conversion StringCalls.ops.toPrimitive visible
    .propertyIsEnumerable (.object StringCalls.origin) (GeneratorMeta.str method.name) u

def Inspected (h : World) (out : Outcome State Objects.Value) :=
  ∃ t u, Prototype h t ∧
    Get getter t StringCalls.origin (key "propertyIsEnumerable") (.object StringCalls.origin)
      3 (.normal (.object enumId),u) ∧
    OwnCheck.Probe.Checked StringCalls.ops.conversion StringCalls.ops.toPrimitive visible
      .propertyIsEnumerable (.object StringCalls.origin) (GeneratorMeta.str method.name) u out

theorem inspected (ok : enumerable h = some out) : Inspected h out := by
  obtain ⟨t,left,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,pick,call⟩ := Assign.bind_some_iff.mp tail
  exact ⟨t,u,prototype left,StringCodes.referenced pick,OwnCheck.Probe.run_iff.mp call⟩

theorem installed :
    Selected initial initial ∧
    Properties.Method.mk ["String","prototype"] method.name method.name method.arity ∈
      Properties.standard "String" ∧
    Get getter initial method.id Assign.lengthKey method.value 3
      (.normal (GeneratorMeta.num 1),initial) ∧
    Inspected initial (.normal (GeneratorMeta.flag false),initial) :=
  ⟨selected rfl,StringCalls.specified method,get_iff.mpr rfl,inspected rfl⟩

end JsProof.Test262.StringPointApply

import Test262StringFlagsLiteral
import Test262DescriptorOperations

/-! Object.getOwnPropertyDescriptor exposes exactly the getter identity
used by the native flags descriptor. Its result is a fresh ordinary
snapshot. Native RegExp slot access and user-defined observation
getters share the same receiver and ordered heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.RegexpFlags
open Objects
open Values (Text)
open StringFlags (prototype accessor)
open PrimitiveHome (key)

inductive Action where
  | log (units : Text)
  | fail
  deriving Repr, Lean.ToExpr

structure State where
  scope : StringFlags.Scope := {}
  emitted : Text := []
  hooks : List (ObjectId × Action) := []
  issued : Nat := 0
  receiver : Option ObjectId := none
  captured : Option ObjectId := none

abbrev World := Heap State

def getterObject := StringScripts.proto 36 [
  (key "length",.data (.primitive (.number .posZero)) false false true),
  (key "name",.data (.primitive (.text (Assignments.ascii "get flags"))) false false true)]

def initial : World :=
  let start : World := ⟨StringFlags.initial.heap.nodes ++ [StringScripts.proto 0],{}⟩
  start.setNode accessor getterObject

def flagsDescriptor := Descriptor.accessor (some accessor) none false true

theorem initial_fields :
    initial.node prototype = some StringFlags.origin ∧
    StringFlags.origin.own Strings.Protocol.flags = some flagsDescriptor ∧
    initial.node accessor = some getterObject ∧ initial.node 6 = some StringHook.errorPrototype :=
  ⟨rfl,rfl,rfl,rfl⟩

def effect (h : World) : Action → Outcome State Objects.Value
  | .log units => (.normal .undef,{h with extra.emitted := h.extra.emitted ++ units})
  | .fail =>
    let (i,t) := h.allocate (StringScripts.proto 6)
    (.throwValue (.object i),t)

def getter : Calls State := fun id v _ h =>
  match StringFlags.builtin id with
  | some f => (RegExpFlags.has prototype (StringFlags.original h.extra.scope) f v,h)
  | none => match h.extra.hooks.find? (fun p => p.1 == id) with
    | some (_,action) => effect h action
    | none => (.typeError,h)

theorem prototype_read (f : RegExpFlags.Flag) :
    Get getter initial prototype f.key (.object prototype) 3 (.normal .undef,initial) := by
  refine ⟨_,.own initial_fields.1 (StringFlags.native f),?_⟩
  apply read_iff.mpr
  change getter (StringFlags.reading f) (.object prototype) [] initial = _
  rw [getter,StringFlags.found]
  rfl

theorem prototype_steps (fs : List RegExpFlags.Flag) :
    RegExpFlags.Steps getter StringFlags.prototype 3 fs initial (.normal [],initial) := by
  induction fs with
  | nil => exact .done
  | cons f _ ih => exact .next (prototype_read f) ih

theorem empty_prototype :
    RegExpFlags.run getter 3 initial (.object StringFlags.prototype) =
      some (.normal (.primitive (.text [])),initial) :=
  RegExpFlags.run_iff.mpr (.object (prototype_steps _))

def snapshot (h : World) : Option (ObjectId × World) := do
  let o ← h.node prototype
  let d ← o.own Strings.Protocol.flags
  return h.allocate (DescriptorScripts.attributes d)

def Snapshotted (h : World) (i : ObjectId) (t : World) :=
  ∃ o d, h.node prototype = some o ∧ o.own Strings.Protocol.flags = some d ∧
    h.allocate (DescriptorScripts.attributes d) = (i,t) ∧ h.node i = none ∧
    t.node i = some (DescriptorScripts.attributes d)

theorem snapshotted (hit : snapshot h = some (i,t)) : Snapshotted h i t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨d,prop,finish⟩ := Assign.bind_some_iff.mp rest
  cases finish
  exact ⟨o,d,node,prop,rfl,h.allocate_fresh (DescriptorScripts.attributes d),h.node_allocate _⟩

def capture (h : World) : Option World := do
  let (i,t) ← snapshot h
  let (.normal (.object fn),u) ← get getter t i (key "get") (.object i) 2 | none
  if fn = accessor then return {u with extra.captured := some fn} else none

def Captured (h t : World) :=
  ∃ i u v, Snapshotted h i u ∧
    Get getter u i (key "get") (.object i) 2 (.normal (.object accessor),v) ∧
    t = {v with extra.captured := some accessor}

theorem captured (ok : capture h = some t) : Captured h t := by
  obtain ⟨⟨i,u⟩,result,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,read,finish⟩ := Assign.bind_some_iff.mp rest
  split at finish
  next fn v =>
    split at finish
    next eq =>
      subst fn
      cases finish
      exact ⟨i,u,v,snapshotted result,get_iff.mpr read,rfl⟩
    next => cases finish
  next => cases finish

end JsProof.Test262.RegexpFlags

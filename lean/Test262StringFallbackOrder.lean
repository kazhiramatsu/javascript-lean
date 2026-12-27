import Test262StringSplitObject

/-! OrdinaryToPrimitive with the string hint. The first method returns
a fresh ordinary object, so the valueOf lookup occurs afterwards on
the original receiver in the extended heap. Returning a primitive
and throwing are both supported by the second method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringFallbackOrder
open Objects
open StringScripts (State World proto)
open StringSplitOrder (Methods Body ops find invoke)

abbrev Result := Outcome State Objects.Value

def inspect (ms : Methods) (h : World) (i : ObjectId) : Option Result := do
  let (.normal (.primitive .undef),u) ← StringScripts.lookup h i StringScripts.primitiveKey | none
  let (.normal f,t) ← StringScripts.lookup u i Conversion.toStringKey | none
  let some .fresh := find ms f | none
  let after := (t.allocate (proto 0)).2
  let (.normal g,v) ← StringScripts.lookup after i Conversion.valueOfKey | none
  let b ← find ms g
  return Conversion.finish ((invoke v b).map Conversion.candidate)

def Fallback (ms : Methods) (h : World) (i : ObjectId) (out : Result) : Prop :=
  ∃ u f t g v b, StringScripts.lookup h i StringScripts.primitiveKey = some (.normal .undef,u) ∧
    StringScripts.lookup u i Conversion.toStringKey = some (.normal f,t) ∧ find ms f = some .fresh ∧
    t.node t.nodes.length = none ∧
    (t.allocate (proto 0)).2.node t.nodes.length = some (proto 0) ∧
    StringScripts.lookup (t.allocate (proto 0)).2 i Conversion.valueOfKey = some (.normal g,v) ∧
    find ms g = some b ∧ out = Conversion.finish ((invoke v b).map Conversion.candidate)

theorem inspected (ok : inspect ms h i = some out) : Fallback ms h i out := by
  obtain ⟨first,exist,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next u =>
    obtain ⟨fn,get,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next f t =>
      split at rest
      next fresh =>
        obtain ⟨next,after,rest⟩ := Assign.bind_some_iff.mp rest
        split at rest
        next g v =>
          obtain ⟨b,found,done⟩ := Assign.bind_some_iff.mp rest
          cases done
          exact ⟨u,f,t,g,v,b,exist,get,fresh,t.allocate_fresh (proto 0),t.node_allocate (proto 0),after,found,rfl⟩
        next => cases rest
      next => cases rest
    next => cases rest
  next => cases rest

theorem Fallback.converts (proof : Fallback ms h i out) :
    Conversion.Exotic.Converts (ops ms).conversion (ops ms).toPrimitive h
      (some .string) (.object i) out := by
  obtain ⟨u,f,t,g,v,b,absent,get,fresh,_,_,second,found,rfl⟩ := proof
  obtain ⟨ready,first⟩ := StringSplitOrder.called fresh t (.object i) []
  obtain ⟨callable,call⟩ := StringSplitOrder.called found v (.object i) []
  have skip := Conversion.Attempts.called (ops := (ops ms).conversion)
    (i:=i) (k:=Conversion.toStringKey) (h:=u) get ready first
  have endStep := Conversion.Attempts.called (ops := (ops ms).conversion)
    (i:=i) (k:=Conversion.valueOfKey) (h:=(t.allocate (proto 0)).2) second callable call
  exact Conversion.Exotic.FromObject.fallback absent rfl
    (Conversion.Ordinary.fallback skip endStep)

theorem Fallback.deterministic (x : Fallback ms h i left) (y : Fallback ms h i right) :
    left = right :=
  Option.some.inj ((Conversion.Exotic.run_iff.mpr x.converts).symm.trans
    (Conversion.Exotic.run_iff.mpr y.converts))

end JsProof.Test262.StringFallbackOrder

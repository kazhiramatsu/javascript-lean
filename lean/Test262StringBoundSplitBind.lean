import Test262StringBoundSplitInput

/-! A single heap carries the wrapper, the limit object and its
method, the global assignment and the class-string initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)

structure Frame where
  wrapper : ObjectId
  limit : Objects.Value
  methods : Methods
  heap : World

def start (p : Program) : Option Frame := do
  let (i,h) ← bind .split p.names.methodId p.names.rest
  let (v,t,ms) ← StringSplitOrder.load h [] (literal p.amount)
  let u ← place t (key p.names.limit) v
  let w ← assign u
  let a ← bare w p.names.tag
  return ⟨i,v,ms,a⟩

def Started (p : Program) (f : Frame) :=
  ∃ h t u w, Bound .split p.names.methodId p.names.rest f.wrapper h ∧
    StringSplitOrder.Loaded h [] (literal p.amount) f.limit t f.methods ∧
    (∀ strict, Placed strict t (key p.names.limit) f.limit u) ∧ Entered u w ∧ Bare w p.names.tag f.heap

theorem started (ok : start p = some f) : Started p f := by
  obtain ⟨⟨i,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,t,ms⟩,obj,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,limit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,called,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨h,t,u,w,bound made,StringSplitOrder.loaded obj,fun strict => placed limit strict,
    entered write,bare_ok called⟩

end JsProof.Test262.StringBoundSplit

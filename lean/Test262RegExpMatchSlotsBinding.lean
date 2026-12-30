import Test262RegExpMatchSlotsRealm

/-! Each initializer uses the bindings created earlier in the same Script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (child Child accessed Bound bound)

def setup (x : Input) : Option (Slots × World) := do
  let e ← RegExpTrack.start initial false x.names
  let a ← e.initialize (key x.subject) x.receiver
  let (.object i,h) ← evaluate x.expr initial | none
  let b ← a.initialize (key x.result) (.object i)
  let j ← child h i RegExpIndices.key
  let c ← b.initialize (key x.pairs) (.object j)
  let s := Slots.mk i j
  guard (live x s c)
  return (s,h)

def Prepared (x : Input) (s : Slots) (h : World) :=
  ∃ e a b c, (∀ strict, RegExpTrack.Started initial strict false x.names e) ∧
    e.initialize (key x.subject) x.receiver = some a ∧
    (∀ strict, e.read (.script strict) (key x.subject) = none ∧
      a.read (.script strict) (key x.subject) = some x.receiver) ∧
    Evaluated x.expr initial (.object s.result) h ∧
    (∀ strict, Bound strict a x.result s.result b) ∧
    Child h s.result RegExpIndices.key s.pairs ∧
    (∀ strict, Bound strict b x.pairs s.pairs c) ∧ ∀ strict, Live x s strict c

theorem prepared (ok : setup x = some (s,h)) : Prepared x s h := by
  obtain ⟨e,scope,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,input,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨v,u⟩,computed,more⟩ := Assign.bind_some_iff.mp more
  cases v with
  | primitive | symbol => cases more
  | object i =>
    obtain ⟨b,result,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨j,read,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨c,indices,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,valid,tail⟩ := Assign.bind_some_iff.mp more
    cases tail
    exact ⟨e,a,b,c,fun strict => RegExpTrack.started strict scope,input,
      fun strict => (RegExpTrack.initialized strict input).2,evaluated computed,
      fun strict => bound strict result,accessed read,fun strict => bound strict indices,
      retained (GeneratorMeta.guarded valid)⟩


end JsProof.Test262.RegExpMatchSlots

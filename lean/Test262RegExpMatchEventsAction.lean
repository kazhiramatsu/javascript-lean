import Test262RegExpMatchEventsJSON

/-! Assign the actual answer before any optional change to proxy
logging, and compare the log only after serialization completes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)
open RegExpCartesian (loadText loaded)
open RegExpSearchTrace (plus Added added)

def muted (p : Header) (b : Bool) : Changes :=
  if b then [(p.enabled,flag false)] else []

def compare (p : Header) (s : Site) (x : Start) (h : World) (v : Objects.Value) :
    Option Text → Option World
  | none => do
    guard (decide (v = .primitive .null) && (binding p.names.answer v).check h)
    return h
  | some expected => do
    let .object j := v | none
    emit p s x j h expected

inductive Compared (p : Header) (s : Site) (x : Start) (h : World) :
    Objects.Value → Option Text → World → Prop where
  | miss : (binding p.names.answer (.primitive .null)).Read h →
      Compared p s x h (.primitive .null) none h
  | object : Emitted p s x j h expected t → Compared p s x h (.object j) (some expected) t

theorem compared (ok : compare p s x h v expected = some t) : Compared p s x h v expected t := by
  cases expected with
  | none =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    cases b
    obtain ⟨valid,bound⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded a)
    have eq : v = .primitive .null := of_decide_eq_true valid
    subst v
    exact .miss (Lookup.read bound)
  | some expected =>
    cases v with
    | object => exact .object (emitted ok)
    | _ => cases ok

def finish (p : Header) (s : Site) (x : Start) (a : Observation)
    (v : Objects.Value) (h : World) : Option World := do
  let t ← place h p.names.answer v
  let u ← update t (muted p a.mute)
  let z ← compare p s x u v a.encoded
  let messages ← loadText z p.names.log
  let expected ← plus a.start a.rest
  guard (decide (messages = expected))
  return z

def Finished (p : Header) (s : Site) (x : Start) (a : Observation)
    (v : Objects.Value) (h z : World) :=
  ∃ t u messages, Placed h p.names.answer v t ∧ Updated t (muted p a.mute) u ∧
    Compared p s x u v a.encoded z ∧ (binding p.names.log (text messages)).Read z ∧
    Added a.start a.rest messages

theorem finished (ok : finish p s x a v h = some z) : Finished p s x a v h z := by
  obtain ⟨_,one,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,two,c⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,three,d⟩ := Assign.bind_some_iff.mp c
  obtain ⟨messages,four,e⟩ := Assign.bind_some_iff.mp d
  obtain ⟨wanted,five,f⟩ := Assign.bind_some_iff.mp e
  obtain ⟨_,six,g⟩ := Assign.bind_some_iff.mp f
  cases g
  have eq : messages = wanted := of_decide_eq_true (GeneratorMeta.guarded six)
  subst wanted
  exact ⟨_,_,_,placed one,updated two,compared three,loaded four,added five⟩

end JsProof.Test262.RegExpMatchEvents

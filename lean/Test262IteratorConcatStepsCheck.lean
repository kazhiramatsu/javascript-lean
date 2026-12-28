import Test262IteratorConcatStepsMethods

/-!
Capture the thrown completion at the first request and continue
from its final heap. The two checks on the completed helper
compare independent result objects. A counted trial instead reads
the shared return counter immediately after the first request.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatSteps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session initial installed begin ask)
open IteratorConcat (Payload)
open IteratorInner (privateKey remember)
open IteratorFrom (each each_iff Executed)


def bind (c : Context) (s : Session) (h : Memory) (name : String) : Memory :=
  match c.track with
  | none => setLocal h name false (.object s.id)
  | some e =>
    let (i,t) := h.allocate {prototype := some root,properties :=
      [(key "calls",.fresh (.object e.calls)),(key "iterator",.fresh (.object s.id))]}
    setLocal t name false (.object i)

theorem bind_phase (c s h x) : (bind c s h x).extra.phase = h.extra.phase := by
  unfold bind
  cases c.track <;> rfl

def current (c : Context) (s : Session) (h : Memory) (name : String) : Bool :=
  match localValue h name,c.track with
  | some (.object i),none => i == s.id
  | some (.object i),some e =>
    decide (staticRead h i (key "iterator") = some (.object s.id)) &&
      decide (staticRead h i (key "calls") = some (.object e.calls))
  | _,_ => false

def thrown (c : Context) (h : Memory) (x : Trial) : Option (Session × Memory) := do
  let _ ← reserve h .constant x.name
  let (s,t) ← begin (actions c) h (arguments c)
  let u := bind c s t x.name
  guard (current c s u x.name)
  let (a,exit,z) ← ask (actions c) s u .next
  guard (IteratorTrace.found z (some x.error) exit)
  return (a,z)

theorem failed {c h x a z} (ok : thrown c h x = some (a,z)) :
    ∃ s t exit, begin (actions c) h (arguments c) = some (s,t) ∧
      (bind c s t x.name).extra.phase ≠ .executing ∧
      IteratorConcat.Asked (actions c) s (bind c s t x.name) .next a (exit,z) ∧
      IteratorTrace.found z (some x.error) exit = true ∧ Iteration.Concat.failed exit := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨s,t⟩,openOk,rest⟩ := unpack rest
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨_,exit,_⟩,step,rest⟩ := unpack rest
  obtain ⟨_,expected,eq⟩ := unpack rest
  cases eq
  refine ⟨s,t,exit,openOk,?_,IteratorConcat.asked step,guarded expected,?_⟩
  · obtain ⟨_,_,_,_,_,_,start,_⟩ := IteratorConcat.began openOk
    rw [bind_phase, start]
    intro no
    cases no
  · have hit := guarded expected
    cases exit with
    | normal => cases hit
    | _ => exact True.intro

def counted (h : Memory) (x : Trial) : Option Memory := do
  let v ← x.count
  let (c,t) := setup h x.body none
  let (_,z) ← thrown c t x
  guard (decide (localValue z "returnCalls" = some (.primitive v)))
  return z

theorem counted_value {h x z} (ok : counted h x = some z) :
    ∃ v s, x.count = some v ∧
      thrown (setup h x.body none).1 (setup h x.body none).2 x = some (s,z) ∧
      localValue z "returnCalls" = some (.primitive v) := by
  obtain ⟨v,obs,rest⟩ := unpack ok
  obtain ⟨⟨s,_⟩,ran,rest⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,obs,ran,of_decide_eq_true (guarded yes)⟩

def matchesExpected (r : Response) (v : Expected) : Bool :=
  match r.1 with
  | .normal (.object i) => decide (staticRead r.2 i doneKey = some (.primitive v.done)) &&
    decide (staticRead r.2 i valueKey = some (.primitive v.value))
  | _ => false

theorem reads {r v} (ok : matchesExpected r v = true) :
    ∃ i, r.1 = .normal (.object i) ∧
      (∀ call, Get call r.2 i doneKey (.object i) r.2.nodes.length (.normal (.primitive v.done),r.2)) ∧
      (∀ call, Get call r.2 i valueKey (.object i) r.2.nodes.length (.normal (.primitive v.value),r.2)) := by
  unfold matchesExpected at ok
  split at ok
  next i hit =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨i,hit,IteratorPlan.static_get (of_decide_eq_true l),IteratorPlan.static_get (of_decide_eq_true r)⟩
  · cases ok

def completedPair (c : Context) (e : Extra) (q : Observations) (s : Session) (h : Memory) :
    Option Memory := do
  let (a,t) ← ask (actions c) s h .next
  guard (matchesExpected t q.afterNext)
  guard (decide (staticRead t.2 e.calls (key "nextCalls") = some (.primitive q.next)))
  guard (decide (staticRead t.2 e.calls (key "openCalls") = some (.primitive q.openCalls)))
  let before ← staticRead t.2 e.calls (key "returnCalls")
  let (_,u) ← ask (actions c) a t.2 .leave
  guard (matchesExpected u q.afterReturn)
  guard (decide (staticRead u.2 e.calls (key "returnCalls") = some before))
  return u.2

def SameCounters (e : Extra) (q : Observations) (t z : Memory) : Prop :=
  staticRead t e.calls (key "nextCalls") = some (.primitive q.next) ∧
  staticRead t e.calls (key "openCalls") = some (.primitive q.openCalls) ∧
  ∃ before, staticRead t e.calls (key "returnCalls") = some before ∧
    staticRead z e.calls (key "returnCalls") = some before

theorem results {c e q s h z} (ok : completedPair c e q s h = some z) :
    ∃ a t b last, IteratorConcat.Asked (actions c) s h .next a t ∧
      IteratorConcat.Asked (actions c) a t.2 .leave b (last,z) ∧
      matchesExpected t q.afterNext = true ∧ matchesExpected (last,z) q.afterReturn = true ∧
      SameCounters e q t.2 z := by
  obtain ⟨⟨_,_⟩,step,rest⟩ := unpack ok
  obtain ⟨_,yes,rest⟩ := unpack rest
  obtain ⟨_,next,rest⟩ := unpack rest
  obtain ⟨_,later,rest⟩ := unpack rest
  obtain ⟨v,read,rest⟩ := unpack rest
  obtain ⟨⟨_,_,_⟩,stop,rest⟩ := unpack rest
  obtain ⟨_,last,rest⟩ := unpack rest
  obtain ⟨_,same,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,_,_,IteratorConcat.asked step,IteratorConcat.asked stop,guarded yes,guarded last,
    of_decide_eq_true (guarded next),of_decide_eq_true (guarded later),_,read,of_decide_eq_true (guarded same)⟩

def tracked (n : Counts) (r : ObjectResult) (q : Observations) (h : Memory) (x : Trial) : Option Memory := do
  let (c,t) := setup h x.body (some (n,r))
  let e ← c.track
  let (s,u) ← thrown c t x
  guard (current c s u x.name)
  completedPair c e q s u

theorem no_restart {n r q h x z} (ok : tracked n r q h x = some z) :
    ∃ c e a u t i j, let config := setup h x.body (some (n,r))
      c = config.1 ∧ c.track = some e ∧ thrown c config.2 x = some (a,u) ∧
      SameCounters e q t z ∧ data z = data u ∧ i ≠ j ∧
      IteratorResult.Created u root .undef true i t ∧ IteratorResult.Created t root .undef true j z := by
  obtain ⟨e,extra,rest⟩ := unpack ok
  obtain ⟨⟨_,_⟩,one,rest⟩ := unpack rest
  obtain ⟨_,_,pair⟩ := unpack rest
  obtain ⟨_,_,_,_,available,bad,_,error⟩ := failed one
  obtain ⟨_,_,_,_,step,stop,_,_,checks⟩ := results pair
  obtain ⟨same,i,j,_,_,ne,first,last⟩ :=
    Iteration.Concat.later_pair bad.2.1 available error step.2.1 stop.2.1
  exact ⟨_,_,_,_,_,_,_,rfl,extra,one,checks,same,ne,first,last⟩
end JsProof.Test262.IteratorConcatSteps

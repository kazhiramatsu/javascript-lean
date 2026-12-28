import Test262IteratorCounterMethods

/-!
The predicate's !== uses strict equality. The loop assertion uses
SameValue, including its distinct treatment of zero and NaN. The
counter in the body is updated on each yielded item. The separate
next after the for-of loop still has to return a completed result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCounter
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

open IteratorBox.Driver (core driver ask)

def counter (h : Memory) (x : String) (n : Number) :=
  setLocal h x true (.primitive (.number n))

def predicate (test : Datum) : IteratorInner.Mapper := fun h value _ => do
  let t ← bump h (some "predicateCalls")
  return (.normal (flag (!GeneratorMeta.strict value (.primitive test))),t)

def observe (h : Memory) (v : V) : Option Memory := do
  let t ← bump h (some "resultCount")
  let c ← localValue t "resultCount"
  guard (Properties.same v c)
  return t

theorem observed {h v t} (ok : observe h v = some t) :
    bump h (some "resultCount") = some t ∧ localValue t "resultCount" = some v := by
  obtain ⟨u,inc,rest⟩ := unpack ok
  obtain ⟨c,read,rest⟩ := unpack rest
  obtain ⟨_,same,eq⟩ := unpack rest
  cases eq
  cases (Properties.same_iff v c).mp (guarded same)
  exact ⟨inc,read⟩

def visit (a : Actions) (r : Record) : Nat → Memory → Option Memory
  | 0,_ => none
  | n+1,h => do
    let (event,t) ← Iteration.step (driver a) true r h
    guard (!(data t).invalid)
    match event with
    | .exhausted => return t
    | .failed .. => none
    | .item v => visit a r n (← observe t v)

inductive Visited (a : Actions) (r : Record) : Memory → Memory → Prop where
  | done : Iteration.Moved (driver a) true r h (.exhausted,t) → (data t).invalid = false →
      Visited a r h t
  | next : Iteration.Moved (driver a) true r h (.item v,t) → (data t).invalid = false →
      observe t v = some u → Visited a r u z → Visited a r h z

theorem visited {a r n h z} (ok : visit a r n h = some z) : Visited a r h z := by
  induction n generalizing h with
  | zero => cases ok
  | succ n ih =>
    rw [visit] at ok
    obtain ⟨⟨event,t⟩,ran,rest⟩ := unpack ok
    obtain ⟨_,safe,rest⟩ := unpack rest
    cases event with
    | exhausted =>
      cases rest
      exact .done (Iteration.step_iff.mp ran) (IteratorTrace.false_of_guard safe)
    | item v =>
      obtain ⟨u,checked,more⟩ := unpack rest
      exact .next (Iteration.step_iff.mp ran) (IteratorTrace.false_of_guard safe) checked (ih more)
    | failed => cases rest

def create (test : Filter) : Option (Actions × ObjectId × Memory) := do
  let (.object i,t) ← IteratorStream.instantiate IteratorFrom.initial test.source | none
  let h := counter t "predicateCalls" test.calls
  let (fn,u) := h.allocate func
  let a := mapActions fn (predicate test.test)
  let (r,b) ← prepare a .filter u i fn
  let (.normal (.object iterator),z) := IteratorTrace.createHelper b r (.filter fn) | none
  return (a,iterator,counter z "resultCount" test.start)

def start (a : Actions) (i : ObjectId) (h : Memory) : Option (Record × Memory) := do
  let (fn,t) ← IteratorBox.Driver.method a h i (.object i)
  IteratorBox.Driver.openRecord a t (.object i) fn

def filter (test : Filter) : Option Memory := do
  let (a,i,h) ← create test
  let (r,t) ← start a i h
  let u ← visit a r 24 t
  guard (decide (localValue u "resultCount" = some (.primitive test.observed)))
  let (.normal (.object j),z) ← ask a u i .next | none
  guard (decide (staticRead z j valueKey = some (.primitive test.value)))
  guard (decide (staticRead z j doneKey = some (.primitive test.done)))
  return z

theorem filtered {test z} (ok : filter test = some z) :
    ∃ a i h r t u j, create test = some (a,i,h) ∧ start a i h = some (r,t) ∧
      Visited a r t u ∧ localValue u "resultCount" = some (.primitive test.observed) ∧
      IteratorTrace.Dispatched (core a) u i .next (.normal (.object j),z) ∧
      staticRead z j valueKey = some (.primitive test.value) ∧
      staticRead z j doneKey = some (.primitive test.done) := by
  obtain ⟨⟨a,i,h⟩,made,rest⟩ := unpack ok
  obtain ⟨⟨r,t⟩,begun,rest⟩ := unpack rest
  obtain ⟨u,walk,rest⟩ := unpack rest
  obtain ⟨_,count,rest⟩ := unpack rest
  obtain ⟨⟨exit,s⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,value,rest⟩ := unpack rest
      obtain ⟨_,done,eq⟩ := unpack rest
      cases eq
      exact ⟨_,_,_,_,_,_,_,made,begun,visited walk,of_decide_eq_true (guarded count),
        (IteratorBox.Driver.asked ran).2.1,of_decide_eq_true (guarded value),of_decide_eq_true (guarded done)⟩
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorCounter

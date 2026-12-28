import Test262AsyncIteratorMapCallbackLaws

/-!
A Promise stored in an async iterator result is not an awaited
source. The familiar compareArray operation observes its identity.
The lexical slot for that Promise is distinct from the ordinary
object with which the Promise was fulfilled.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries)

def result (s : World) (i : Nat) : Option Async.Outcome :=
  match s.tasks.lookup i with
  | some (.settled o) => some o
  | _ => none

def Check.matches (check : Check) (s : World) : Bool :=
  let r := (state s).ready
  match check with
  | .count n => decide ((state s).count = n)
  | .compare xs =>
    match r.heap.node r.target with
    | some o =>
      decide (o.own lengthKey = some (Arrays.lengthDesc xs.length true)) &&
        AsyncIteratorCopy.matchesAt o 0 (xs.map fun n => .number (.ofNat n))
    | none => false
  | .identity =>
    match r.heap.node r.target,(state s).saved with
    | some o,some id =>
      decide (o.own lengthKey = some (Arrays.lengthDesc 1 true)) &&
      decide (o.own (indexKey 0) = some (.fresh (.object prom))) &&
      decide (result s id = some contained)
    | _,_ => false

def step (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) : Option World := do
  match event with
  | .thenable i n => invoke s i src dst n out
  | .answer k => respond s src dst k out
  | .fetched k n =>
    let .fulfilled v := out | none
    apply s dst k n v
  | .projected k x =>
    guard (out = .fulfilled (scalar x))
    write s dst k (ArrayFrom.index x)
  | .compare check =>
    guard (out = delivered)
    guard (check.matches s)
    (changeState s {state s with compared:=true}).settle dst unit

def model (initial : Trace) : AsyncIteratorReject.Assertion.Model Unit Event Trace :=
  ⟨initial,fun _ _ _ => none,step,some⟩

def engine (s : World) := AsyncFromSync.engine (AsyncIteratorReject.Assertion.handle (model (state s)))

def reserve (s : World) : Input → Option World
  | .wrapped => do
    let .primitive .undef ← Indexed.read (state s).ready.heap source thenKey | none
    let (id,t) ← fulfilled s contained
    return changeState t {state t with saved:=some id}
  | _ => some s

def Program.start (p : Program) : Option World := do
  let r ← p.input.prepare
  let initial := Trace.mk r p.mapper none 0 false
  let (main,s) := allocate (α:=Unit) (β:=Event) {extra:={state:=initial}}
  let s ← reserve s p.input
  let (subject,t) := allocate s
  let u ← pull t subject 0
  let t ← waitOn u subject main (.step (.compare p.check))
  attach t main .report

theorem identity {s : World} (ok : Check.identity.matches s = true) :
    ∃ o id, (state s).ready.heap.node (state s).ready.target = some o ∧
      o.own lengthKey = some (Arrays.lengthDesc 1 true) ∧
      o.own (indexKey 0) = some (.fresh (.object prom)) ∧ prom ≠ source ∧
      (state s).saved = some id ∧ result s id = some contained := by
  dsimp only [Check.matches] at ok
  split at ok
  · next o id owned saved =>
    repeat rw [Bool.and_eq_true] at ok
    exact ⟨o,id,owned,of_decide_eq_true ok.1.1,
      of_decide_eq_true ok.1.2,by decide,saved,of_decide_eq_true ok.2⟩
  · cases ok

theorem inspected {s : World} {xs} (ok : (Check.compare xs).matches s = true) :
    ∃ o, (state s).ready.heap.node (state s).ready.target = some o ∧
      o.own lengthKey = some (Arrays.lengthDesc xs.length true) ∧
      ∀ j v vs, xs.drop j = v :: vs →
        o.own (indexKey j) = some (.fresh (ArrayFrom.index v)) := by
  dsimp only [Check.matches] at ok
  split at ok
  · next o owned =>
    rw [Bool.and_eq_true] at ok
    refine ⟨o,owned,of_decide_eq_true ok.1,?_⟩
    intro j v vs hit
    have item : (xs.map fun n => Datum.number (.ofNat n)).drop j =
        .number (.ofNat v) :: vs.map (fun n => .number (.ofNat n)) := by
      rw [← List.map_drop,hit];rfl
    have observed := AsyncIteratorCopy.match_value ok.2 j item
    rw [Nat.zero_add] at observed
    exact observed
  · cases ok
end JsProof.Test262.AsyncIteratorMap

import Test262AsyncIteratorCloseReturn

/-!
The postcondition on the callback is checked on the actual first
item. A wrong assertion inside the callback cannot validate the
outer constructor assertion. A rejection from an async mapper must
first go through Await. A synchronous throw starts close immediately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorClose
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
open AsyncIteratorReject (Tokens Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncIteratorCopy (Cell Item)

def lockedWrite (s : World) (dst : Nat) (a : Active) (v : V) : Option World := do
  let (.typeError,t) ← ArrayFrom.ordinaryDefine a.heap a.target 0 v | none
  close s dst {a with heap:=t} .typeError

def applyItem (s : World) (dst : Nat) (a : Active) (v : V) : Option World := do
  match a.attempt.cause with
  | .locked => lockedWrite s dst a v
  | .mapper b expected ctor =>
    if let some n := expected then guard (v = ArrayFrom.index n)
    if b then ready s (ctor.failure dst) dst (.mapFailed ctor)
    else close s dst a ctor

def resume (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    Option World := do
  let some a := s.extra.state.current | none
  match event with
  | .asyncNext id => applyItem s dst a (← receive a.heap id out)
  | .syncNext =>
    let .item p false ← s.answer src out | none
    let .scalar d := p.value | none
    applyItem s dst a (.primitive d)
  | .mapFailed ctor =>
    guard (out = ctor.failure dst)
    close s dst a ctor
  | .closed ctor => resumeClose s dst ctor out
  | .tick _ | .mark => none

def after (s : World) : Option World := do
  let state := s.extra.state
  let some a := state.current | none
  guard (state.resumed && !state.observed)
  let required := match a.attempt.source with | .custom _ => 1 | _ => 0
  guard (decide (state.closes = required))
  return replace s {state with observed:=true}

def model : AsyncIteratorReject.Assertion.Model Attempt Event Trace :=
  {initial:={},launch,step:=resume,after}

theorem sync_mapper {a : Active} {ctor}
    (form : a.attempt.cause = .mapper false none ctor) (s : World) (dst : Nat) (v : V) :
    applyItem s dst a v = close s dst a ctor := by
  rw [applyItem,form];rfl

theorem mapped_later {a : Active} {ctor}
    (form : a.attempt.cause = .mapper true none ctor) (s : World) (dst : Nat) (v : V) :
    ∃ t, applyItem s dst a v = some t ∧ t.extra = s.extra ∧
      t.tasks.queue = s.tasks.queue ++
        [(.client s.tasks.fresh dst (.step (.mapFailed ctor)),ctor.failure dst)] := by
  obtain ⟨_,go,unchanged,queued,_⟩ :=
    ready_queue s dst (.mapFailed ctor) (ctor.failure dst) rfl
  rw [applyItem,form]
  exact ⟨_,go,unchanged,queued⟩

theorem wrong_argument {a : Active} {s : World} {dst b n ctor v}
    (form : a.attempt.cause = .mapper b (some n) ctor) (bad : v ≠ ArrayFrom.index n) :
    applyItem s dst a v = none := by
  rw [applyItem,form]
  dsimp only
  rw [guard,ite_eq_right bad]
  rfl

theorem incompatible {s : World} {dst : Nat} {a : Active} {h}
    (made : freshReceiver h = some (a.target,a.heap)) (v : V) :
    lockedWrite s dst a v = close s dst a .typeError := by
  rw [lockedWrite,(refused made v).2.2];rfl

theorem required {s t : World} (ok : after s = some t) :
    t.extra.state.observed = true ∧ t.extra.state.resumed = true ∧
    ∃ a, t.extra.state.current = some a ∧
      t.extra.state.closes = (match a.attempt.source with | .custom _ => 1 | _ => 0) := by
  dsimp only [after] at ok
  split at ok
  · next a active =>
    obtain ⟨_,test,rest⟩ := unpack ok
    have resumed := (Bool.and_eq_true_iff.mp (guarded test)).1
    obtain ⟨_,checked,rest⟩ := unpack rest
    cases rest
    exact ⟨rfl,resumed,a,active,of_decide_eq_true (guarded checked)⟩
  · cases ok
end JsProof.Test262.AsyncIteratorClose

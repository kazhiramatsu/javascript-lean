import Test262AsyncIteratorConstructAcquire

/-!
Only a failure to define the indexed property closes a still-active
iterator. Reaching done or a captured length performs the last Set.
Even an abrupt final Set never runs a return method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

inductive Event where
  | answer (k : Nat)
  | promise (k id : Nat)
  | element (k : Nat)
  | closed
  | verify (trial : Trial) (rest : List Trial)

structure Trace where
  current : Option Active := none
  calls : Log := []
  checked : Nat := 0
  closes : Nat := 0

abbrev World := AsyncIteratorReject.Assertion.World Input Event Trace
abbrev Message := AsyncIteratorReject.Assertion.Handler Input Event
def unit := AsyncIteratorReject.Assertion.unit

def changeState (s : World) (t : Trace) : World :=
  {s with extra:={s.extra with state:=t}}

def store (s : World) (a : Active) :=
  changeState s {s.extra.state with current:=some a,calls:=a.calls}

def active (s : World) (a : Active) (h : Memory) :=
  store s {a with heap:=h}

def delivered (id : Nat) := Async.Outcome.fulfilled (.object (3*id+2))
def failed (id : Nat) := Constructor.typeError.failure id

def settle (s : World) (id : Nat) (out : Async.Outcome) : Option World := do
  let t ← s.settle id out
  guard (!t.extra.state.current.any (fun a => a.heap.extra.bad))
  return t

def complete (s : World) (a : Active) (h : Memory) :=
  store s {a with heap:=h,exhausted:=true}

def finish (s : World) (a : Active) (dst k : Nat) : Option World := do
  let (status,h) ← a.builder.finish a.heap a.target k
  let t := complete s a h
  match status with
  | .normal () =>
    let .primitive .undef ← Indexed.read h a.target (key "then") | none
    settle t dst (delivered dst)
  | .typeError => settle t dst (failed dst)
  | .throwValue (.object i) =>
    guard (h.extra.error = some i)
    settle t dst (.rejected (.testError i))
  | _ => none

def ready (s : World) (dst : Nat) (event : Event) (out : Async.Outcome) : Option World := do
  let (id,u) := allocate s
  waitOn (← u.settle id out) id dst (.step event)

def submit (s : World) (dst : Nat) (event : Event) (q : AsyncFromSync.Request)
    (plan : AsyncFromSync.Step) : Option World := do
  let (id,u) ← s.submit q plan
  waitOn u id dst (.step event)

def namedClose (s : World) (a : Active) (dst : Nat) (async : Bool) : Option World := do
  let .object fn ← Indexed.read a.heap source returnKey | none
  guard (fn = AsyncIteratorClose.returning)
  let (i,h) := a.heap.allocate AsyncIteratorClose.doneObject
  let u := store s {a with heap:=h,returned:=true}
  if async then ready u dst .closed (AsyncIteratorClose.result i)
  else
    let method ← AsyncIteratorClose.readReturn h i
    submit u dst .closed AsyncIteratorClose.leaveRequest (AsyncIteratorClose.leaving method)

def close (s : World) (a : Active) (dst : Nat) : Option World := do
  guard (!a.exhausted)
  let t := changeState s {s.extra.state with closes:=s.extra.state.closes+1}
  match a.path with
  | .ordinary (.indexed ..) _ => settle s dst (failed dst)
  | .ordinary (.sync i _) _ =>
    let .primitive .undef ← Indexed.read a.heap i returnKey | none
    submit t dst .closed AsyncIteratorClose.leaveRequest (AsyncIteratorClose.leaving .absent)
  | .named async _ => namedClose t a dst async

theorem no_close_after_done {a : Active} (s : World) (id : Nat)
    (done : a.exhausted = true) : close s a id = none := by
  unfold close;rw [done];rfl

theorem normal_length {a : Active} {h k} (s : World) (dst : Nat)
    (ok : a.builder.finish a.heap a.target k = some (.normal (),h))
    (plain : Indexed.read h a.target (key "then") = some .undef) :
    finish s a dst k = settle (complete s a h) dst (delivered dst) := by
  unfold finish;rw [ok];simp only [Option.bind_eq_bind,Option.bind];rw [plain];rfl

theorem denied_length {a : Active} {h k} (s : World) (dst : Nat)
    (ok : a.builder.finish a.heap a.target k = some (.typeError,h)) :
    finish s a dst k = settle (complete s a h) dst (failed dst) := by
  unfold finish;rw [ok];rfl
end JsProof.Test262.AsyncIteratorConstruct

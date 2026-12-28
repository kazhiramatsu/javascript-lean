import Test262AsyncIteratorCloseRequest

/-!
AsyncIteratorClose gets return at the point of abrupt completion.
The sync adapter has a return method even when ArrayIterator has
none. Its absent-underlying branch resolves a done result with no
unwrap. With a user return method the adapter reads done and value
and unwraps the absent value. The native async branch never reads
these fields during close.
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

def leaveRequest : AsyncFromSync.Request := ⟨.leave,none⟩
def leaving (method : AsyncFromSync.Method) :=
  AsyncFromSync.adapter {next:=.absent,leave:=method} leaveRequest

def doneObject := plain.put doneKey (.fresh (flag true))

def readReturn (h : Memory) (id : Nat) : Option AsyncFromSync.Method := do
  let .primitive (.flag done) ← Indexed.read h id doneKey | none
  let v ← Indexed.read h id valueKey
  let x ← AsyncIteratorCopy.convert [] v
  return .object (.values done x.wrapper)

theorem no_return :
    leaving .absent = ⟨[.get .leave],.item .undef true⟩ := rfl

theorem returned :
    let m := AsyncFromSync.Method.object (.values true (.plain .undef))
    leaving m = ⟨[.get .leave,.call leaveRequest,.readDone,.readValue,
      .promiseResolve (.plain .undef),.pause (.wrapper (.item .undef true))],.item .undef true⟩ :=
  rfl

def awaitSync (s : World) (dst : Nat) (pending : Constructor) (m : AsyncFromSync.Method) :
    Option World := do
  let (src,u) ← s.submit leaveRequest (leaving m)
  waitOn u src dst (.step (.closed pending))

def count (s : World) (n : Nat) : World :=
  replace s {s.extra.state with closes:=s.extra.state.closes+n}

def customExit (s : World) (dst : Nat) (a : Active) (pending : Constructor) :
    Exit → Option World
  | .ordinary => do
    let (id,h) := a.heap.allocate doneObject
    let u := replace s {s.extra.state with current:=some {a with heap:=h}}
    awaitSync u dst pending (← readReturn h id)
  | .resolved =>
    let (id,h) := a.heap.allocate doneObject
    let u := replace s {s.extra.state with current:=some {a with heap:=h}}
    ready u (result id) dst (.closed pending)
  | .rejected reason =>
    ready s (reason.failure s.tasks.fresh) dst (.closed pending)
  | .waiting =>
    let (src,t) := allocate s
    waitOn (replace t {t.extra.state with pending:=some src}) src dst (.step (.closed pending))

def close (s : World) (dst : Nat) (a : Active) (pending : Constructor) : Option World := do
  guard (s.extra.state.closes = 0)
  let method ← Indexed.read a.heap a.iterator returnKey
  match a.attempt.source with
  | .literal .. =>
    guard (method = .undef)
    awaitSync s dst pending .absent
  | .custom ch =>
    guard (method = .object returning ∧ a.iterator = source)
    customExit (count s 1) dst a pending ch.exit

def resumeClose (s : World) (dst : Nat) (original : Constructor)
    (_inner : Async.Outcome) : Option World :=
  let resumed := {s.extra.state with resumed:=true}
  (replace s resumed).settle dst (original.failure dst)

theorem preexisting_throw (s : World) (dst : Nat) (pending : Constructor)
    (first second : Async.Outcome) :
    resumeClose s dst pending first = resumeClose s dst pending second := rfl

theorem keeps_throw {s t : World} {dst pending inner ks}
    (waiting : s.tasks.lookup dst = some (.pending ks))
    (done : resumeClose s dst pending inner = some t) :
    t.tasks.lookup dst = some (.settled (pending.failure dst)) ∧ t.extra.state.resumed = true ∧
    t.tasks.queue = s.tasks.queue ++ Async.jobs ks (pending.failure dst) := by
  have settled := Async.State.settle_pending waiting (pending.failure dst) rfl
  obtain ⟨_,hit,rest⟩ := unpack done
  cases Option.some.inj (hit.symm.trans settled)
  cases rest
  exact ⟨Async.State.put_here _ _ _,rfl,rfl⟩

theorem waiting_return (s : World) (dst : Nat) (a : Active) (pending : Constructor) :
    ∃ t, customExit s dst a pending .waiting = some t ∧
      t.tasks.queue = s.tasks.queue ∧ t.extra.state.pending = some s.tasks.fresh ∧
      t.tasks.lookup s.tasks.fresh =
        some (.pending [.client s.tasks.fresh dst (.step (.closed pending))]) := by
  exact ⟨_,repack (Async.State.subscribe_pending s.tasks.allocated _) rfl,
    rfl,rfl,Async.State.put_here _ _ _⟩
end JsProof.Test262.AsyncIteratorClose

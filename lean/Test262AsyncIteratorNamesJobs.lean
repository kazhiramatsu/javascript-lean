import Test262AsyncIteratorNamesPending
import Test262AsyncIteratorMapPull

/-!
The saved iterator record is responsible for pulling the next
element. Only the asynchronous fulfilment of the returned thenable
permits a destination write or another source request.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorNames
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorMap (scalar multiply)
open AsyncIteratorReject.Assertion (allocate waitOn attach unit)
open Assignments (ascii)

open AsyncIteratorMap (delivered)

def prepare (p : Program) : Option Trace := do
  let r ← (AsyncIteratorCopy.Input.array (p.values.map Cell.scalar) false).start
  return {ready:={r with heap:=r.heap.setNode logId freshLog}}

def pull (s : World) (dst k : Nat) : Option World := do
  guard (k < ArraySearch.limit)
  let r := (state s).ready
  let .sync i fn := r.route | none
  let (done,item,h) ← AsyncIteratorCopy.nextSync r.heap i fn r.promises
  let (id,t) ← (withHeap s h).submit request (AsyncIteratorCopy.plan item done)
  waitOn t id dst (.step (.answer k))

def finish (s : World) (dst k : Nat) : Option World := do
  let r := (state s).ready
  let (.normal (),h) ← ArrayFrom.arrayLength r.heap r.target k | none
  let .primitive .undef ← Indexed.read h r.target thenKey | none
  (withHeap s h).settle dst delivered

def write (s : World) (dst k : Nat) (out : Async.Outcome) : Option World := do
  let .fulfilled (.scalar d) := out | none
  let r := (state s).ready
  let (.normal (),h) ← ArrayFrom.arrayDefine r.heap r.target k (.primitive d) | none
  pull (withHeap s h) dst (k+1)

theorem before_next {s dst k out t} (ok : write s dst k out = some t) :
    ∃ d h, out = .fulfilled (.scalar d) ∧
      ArrayFrom.arrayDefine (state s).ready.heap (state s).ready.target k (.primitive d) =
        some (.normal (),h) ∧ pull (withHeap s h) dst (k+1) = some t := by
  unfold write at ok
  split at ok
  · obtain ⟨⟨result,h⟩,put,ok⟩ := unpack ok
    cases result with
    | normal u => cases u;exact ⟨_,_,rfl,put,ok⟩
    | _ => cases ok
  · cases ok

def check (p : Program) (s : World) : Bool :=
  let r := (state s).ready
  checkArray r.heap r.target p.result && checkArray r.heap logId (p.calls.map Datum.text)

def act (p : Program) (s : World) (src dst : Nat) (event : Event)
    (out : Async.Outcome) : Option World := do
  match event with
  | .answer k =>
    let .item x done ← s.answer src out | none
    if done then return ← finish s dst k
    let .num n := x | none
    capture s p dst n k
  | .thenJob c => invoke p s c src dst out
  | .projected k => write s dst k out
  | .compare =>
    guard (decide (out = delivered))
    guard (check p s)
    (update s {state s with compared:=true}).settle dst unit

def model (p : Program) (initial : Trace) : AsyncIteratorReject.Assertion.Model Unit Event Trace :=
  ⟨initial,fun _ _ _ => none,act p,some⟩

def Program.engine (p : Program) (s : World) :=
  AsyncFromSync.engine (AsyncIteratorReject.Assertion.handle (model p (state s)))

def Program.start (p : Program) : Option World := do
  let initial ← prepare p
  let (main,s) := allocate (α:=Unit) (β:=Event) {extra:={state:=initial}}
  let (subject,t) := allocate s
  let u ← pull t subject 0
  let t ← waitOn u subject main (.step .compare)
  attach t main .report

def outcome (s : World) (i : Nat) : Option Async.Outcome :=
  match s.tasks.lookup i with
  | some (.settled o) => some o
  | _ => none

theorem answered {s src dst k x out p}
    (given : s.answer src out = some (.item (.num x) false)) :
    act p s src dst (.answer k) out = capture s p dst x k := by
  unfold act;rw [given];rfl
end JsProof.Test262.AsyncIteratorNames

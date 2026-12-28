import Test262AsyncIteratorThenableRealm

/-!
Get("then") happens in the current job. NewPromiseResolveThenableJob
runs the captured callback later with the original receiver and the
two resolving functions for a fresh capability. Its return is ignored.
An abrupt throw instead invokes the paired reject function. The only
object returned by resolve is the non-thenable expected object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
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
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

inductive Event where
  | assimilate (body : Body)
  | unwrap
  | next
  | element
  | mapped
  | finish
  | compare (check : Check)
  | cleanup (n : Nat)
  | notify

structure Trace where
  current : Option Active := none
  fetched : Nat := 0
  invoked : Nat := 0
  counter : Nat := 0
  closed : Nat := 0
  compared : Bool := false

abbrev World := AsyncIteratorReject.Assertion.World Request Event Trace
abbrev Handler := AsyncIteratorReject.Assertion.Handler Request Event
abbrev Job := AsyncFromSync.Job Handler

def replace (s : World) (t : Trace) : World :=
  {s with extra:={s.extra with state:=t}}

def store (s : World) (a : Active) := replace s {s.extra.state with current:=some a}

def expected := Async.Value.object 0
def delivered := Async.Outcome.fulfilled (.object 1)
def zero := Async.Value.scalar (.number .posZero)
def thrown := Async.Outcome.rejected (.testError 0)
def emptyThrow := Async.Outcome.rejected (.scalar .undef)
def unit := AsyncIteratorReject.Assertion.unit

inductive Callback where
  | resolve (id : Nat)
  | reject (id : Nat)
  deriving DecidableEq

inductive Action where
  | called (f : Callback) (value : Async.Value)
  | abrupt (v : Async.Value)

def Body.act (id : Nat) : Body → Action
  | .resolve => .called (.resolve id) expected
  | .reject => .called (.reject id) (.testError 0)
  | .raise => .abrupt (.testError 0)
  | .rejectUndefined => .called (.reject id) (.scalar .undef)

def Callback.apply (s : World) (value : Async.Value) : Callback → Option World
  | .resolve i => s.settle i (.fulfilled value)
  | .reject i => s.settle i (.rejected value)

def pair (i : Nat) := [Callback.resolve i,.reject i]

def action (s : World) (a : Active) (id : Nat) (body : Body) : Option World := do
  match body.act id with
  | .abrupt v => Callback.apply s v (.reject id)
  | .called f v =>
    if let .resolve _ := f then
      let .primitive .undef ← Indexed.read a.heap expectedObject thenKey | none
    f.apply s v

def triggered (s : World) (a : Active) := replace s {s.extra.state with
    invoked:=s.extra.state.invoked+1
    counter:=if a.request.count then s.extra.state.counter+1 else s.extra.state.counter}

def invoke (s : World) (id fn : Nat) (receiver : V) (args : List Callback)
    (body : Body) : Option World := do
  guard (decide (fn = thenMethod ∧ receiver = .object actor ∧ args = pair id))
  let some a := s.extra.state.current | none
  action (triggered s a) a id body

def job (id : Nat) (body : Body) : Job :=
  (.client thenMethod id (.step (.assimilate body)),unit)

def enqueue (s : World) (a : Active) (x : V) : Option (Nat × World) := do
  let .object i := x | none
  guard (decide (i = actor))
  let .object fn ← Indexed.read a.heap i thenKey | none
  guard (decide (fn = thenMethod))
  let body ← a.request.source.behavior
  let (id,u) := allocate s
  let t := replace u {u.extra.state with fetched:=u.extra.state.fetched+1}
  return (id,{t with tasks:={t.tasks with queue:=t.tasks.queue ++ [job id body]}})

def settled (s : World) (out : Async.Outcome) : Option (Nat × World) := do
  let (id,t) := allocate s
  return (id,← t.settle id out)

def wrap (s : World) (a : Active) (x : V) : Option (Nat × World) :=
  match x with
  | .primitive d => settled s (.fulfilled (.scalar d))
  | _ => enqueue s a x

theorem exact_receiver {s t : World} {id fn receiver args body}
    (hit : invoke s id fn receiver args body = some t) :
    fn = thenMethod ∧ receiver = .object actor ∧ args = pair id := by
  obtain ⟨_,test,_⟩ := unpack hit
  exact of_decide_eq_true (guarded test)

theorem throw_converts (s : World) (id : Nat) :
    invoke s id thenMethod (.object actor) (pair id) .raise =
      invoke s id thenMethod (.object actor) (pair id) .reject := rfl
end JsProof.Test262.AsyncIteratorThenable

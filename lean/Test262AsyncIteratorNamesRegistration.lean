import Test262AsyncIteratorNamesThen
import Test262AsyncIteratorMapLoop

/-!
Separate queue construction and settlement from the scheduling laws.
Only pending resolution invokes the captured method.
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

inductive Event where
  | answer (index : Nat)
  | thenJob (context : Context)
  | projected (index : Nat)
  | compare

structure Trace where
  ready : AsyncIteratorCopy.Ready
  requests : List Nat := []
  completions : List Nat := []
  compared : Bool := false

abbrev Handler := AsyncIteratorReject.Assertion.Handler Unit Event
abbrev World := AsyncIteratorReject.Assertion.World Unit Event Trace
abbrev Job := AsyncFromSync.Job Handler

def state (s : World) := s.extra.state
def update (s : World) (new : Trace) := {s with extra:={s.extra with state:=new}}
def withHeap (s : World) (h : Memory) :=
  update s {state s with ready:={(state s).ready with heap:=h}}

def enqueue (s : World) (c : Context) (fn id : Nat) : World :=
  {s with tasks:={s.tasks with queue:=s.tasks.queue ++ [(.client fn id (.step (.thenJob c)),unit)]}}

def register (s : World) (c : Context) (fn dst : Nat) : Option World := do
  let (id,t) := allocate s
  waitOn (enqueue t c fn id) id dst (.step (.projected c.index))

def capture (s : World) (p : Program) (dst x k : Nat) : Option World := do
  let (c,h) ← mapping (state s).ready.heap p.mapping x k
  let (.normal (.object fn),t) ← getThen c h | none
  guard (decide (fn = c.method))
  let u := withHeap s t
  register (update u {state u with requests:=(state u).requests ++ [k]}) c fn dst

def invoke (p : Program) (s : World) (c : Context) (fn dst : Nat)
    (out : Async.Outcome) : Option World := do
  guard (decide (out = unit ∧ fn = c.method))
  let h ← log (state s).ready.heap c.callName
  let n ← multiply c.argument p.factor (scalar c.argument)
  let t := withHeap s h
  (update t {state t with completions:=(state t).completions ++ [c.index]}).settle
    dst (.fulfilled (scalar n))
end JsProof.Test262.AsyncIteratorNames

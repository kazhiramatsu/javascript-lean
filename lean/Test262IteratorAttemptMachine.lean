import Test262IteratorAttemptRead

/-!
Allocate a fresh callback object for each call on the same sample.
The first actual invocation executes the try/catch before appending the
observed element, index and receiver. A caught failed resize marks the
attempt complete while retaining the old backing size. Array methods
share the generic callback engine, including HasProperty, species,
initial accumulators and reverse traversal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

open IteratorResizeCallback (base species allocated)
open ArrayCallback (Loop)

def emptyBuffer (n : Nat) : Buffer := ⟨n,fun _ => 0⟩
def tracking : Region := ⟨0,none⟩

structure Frame where
  call : Call
  input : Memory
  size : Nat
  allowed : Bool

def Frame.attempt (q : Frame) := q.call.attempt
def Frame.method (q : Frame) := q.attempt.method
def Frame.after (q : Frame) := if q.allowed then q.attempt.size else q.size
def Frame.change (q : Frame) : IteratorResize.Change := ⟨1,q.attempt.size⟩
def Frame.plan (q : Frame) : Plan :=
  ⟨emptyBuffer q.size,tracking,if q.allowed then some q.change else none⟩

def Frame.before (q : Frame) : Memory :=
  ⟨q.input.nodes ++ [({} : Object)],{}⟩

def Frame.callback (q : Frame) : V := .object q.input.nodes.length
def Frame.request (q : Frame) : ArrayCallback.Request :=
  ⟨q.method,.object owner,q.callback,q.attempt.seed.map Objects.Value.primitive⟩

def Answer.value (idx : Datum) : Answer → V
  | .index => .primitive idx
  | .back d => .primitive d

def indexArg (fold : Bool) : List V → Option Datum
  | [_,.primitive i,.object key] => if !fold && key == owner then some i else none
  | [_,_,.primitive i,.object key] => if fold && key == owner then some i else none
  | _ => none

def Frame.invoke (q : Frame) (h : Memory) (arg : Invocation) : Option (Outcome State V) := do
  guard (arg.callback = q.callback)
  let idx ← indexArg q.method.folds arg.args
  return (.normal (q.attempt.answer.value idx),{h with extra := h.extra.push q.change idx})

def Frame.ops (q : Frame) : ArrayCallback.Ops State where
  base := base q.plan false
  callable _ v := decide (v = q.callback)
  invoke := q.invoke
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine

def Frame.run (q : Frame) := ArrayCallback.run q.ops q.before q.request 3

def Frame.loop (q : Frame) : Loop State :=
  ⟨q.ops,q.request,owner,q.size,(q.method.allocation q.size).map (fun _ => q.before.nodes.length)⟩

def Frame.start (q : Frame) : Memory :=
  match q.method.allocation q.size with
  | none => q.before
  | some n => (q.before.allocate (Arrays.build (some IteratorIndexed.arrayProto) n [])).2

theorem Frame.fresh (q : Frame) :
    q.input.allocate ({} : Object) = (q.input.nodes.length,{q.before with extra:=q.input.extra}) ∧
    q.start.extra = {} := by
  refine ⟨rfl,?_⟩
  rw [Frame.start]
  split <;> rfl

theorem count_tracking (s : Buffer) : IteratorResizeCallback.cells tracking s = s.size := by
  unfold IteratorResizeCallback.cells IteratorResize.Region.length
  rw [ite_eq_left (show tracking.endPos ≤ s.size from Nat.zero_le _)]
  rfl

theorem Frame.prepared (q : Frame) (small : q.size ≤ 3) :
    ArrayCallback.prepare q.ops q.before q.request = some (.normal q.loop,q.start) := by
  have n := Nat.le_trans small (show 3 ≤ ArraySearch.limit from by decide)
  have getLength : q.ops.base.get q.before owner lengthKey =
      some (.normal (ArrayFrom.index q.size),q.before) := by
    change some (Objects.Completion.normal (ArrayFrom.index
      (IteratorResizeCallback.cells tracking (emptyBuffer q.size))),q.before) = _
    rw [count_tracking];rfl
  rw [ArrayCallback.captured (i:=owner) (t:=q.before) (u:=q.before) (v:=q.before)
    (size:=ArrayFrom.index q.size) (n:=ArraySearch.truncate (.ofNat q.size))
    rfl getLength rfl,ArraySearch.length_nat n]
  have callable : q.ops.callable q.before q.request.callback = true := by
    change decide (q.callback = q.callback) = true
    exact decide_eq_true rfl
  unfold Frame.loop Frame.start
  cases allocation : q.method.allocation q.size with
  | none => exact ArrayCallback.no_allocation callable allocation
  | some amount =>
    have bound : amount ≤ Arrays.maxLength := by
      cases op : q.method <;> rw [op] at allocation <;> cases allocation
      · exact Nat.le_trans small (by decide)
      · exact Nat.zero_le _
    apply ArrayCallback.species callable allocation
    change ArraySpecies.create species q.before owner amount = _
    rw [allocated,ArrayFrom.arrayTarget,decide_eq_true (show (some amount).getD 0 ≤ _ from bound)]
    rfl

variable {q : Frame} {z : Trail State}

theorem traverses (small : q.size ≤ 3) (ok : ArrayCallback.Executes q.ops q.before q.request z) :
    ArrayCallback.Visits q.loop q.start q.loop.begin 0 z := by
  cases ok with
  | typeError hit | thrown hit => rw [q.prepared small] at hit;cases hit
  | ready hit visits => rw [q.prepared small] at hit;cases hit;exact visits
end JsProof.Test262.IteratorAttempt

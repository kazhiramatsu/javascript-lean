import Test262TypedStaticAbruptMachine

/-!
The original Test262Error escapes with the state left by valueOf.
One and only one element was committed. Every permitted encoding and
both byte orders give the checked first lane and preserve the suffix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedStaticStore (slots request record Valid Committed)

open TypedStaticValues (mapId unsupported exception)

def trace (p : Program) (mapped : Bool) : List (V × List V) :=
  let last : V × List V := (.object throwing,[])
  match p.action with
  | .from x _ =>
    if mapped then [(.undef,[.primitive x,number 0]),(.undef,[.object throwing,number 1]),last]
    else [last]
  | .ofItems .. => [(.object returning,[]),last]

abbrev Finished (p : Program) (mapped : Bool) (z : End State) : Prop :=
  z.phase = .put ∧ TypedStaticValues.Check p.batch z ∧
  Iteration.Indexed.read z.heap variableId (key "lastValue") = some p.action.expect ∧
  z.heap.extra.mapped = trace p mapped ∧ z.heap.extra.raw = [p.action.firstValue]

def evaluate (p : Program) (mapped : Bool) (m : V) :=
  run (p.context mapped) (ops p (TypedStaticValues.reference p.batch)) 60 (initial p m) .start

def check (p : Program) (mapped : Bool) (m : V) :=
  match evaluate p mapped m with
  | none => false
  | some z =>
    decide (Finished p mapped z) && TypedStaticValues.signalled z true &&
      (p.family.elements true).all fun e =>
        decide (TypedArrayWrite.isBig e = p.batch.g.big) && (normalize e z.heap.extra.raw).isSome

abbrev ReadMarker (h : Memory) (v : V) :=
  ∀ fn : Calls State, Get fn h variableId (key "lastValue") (.object variableId)
    h.nodes.length (.normal v,h)

structure Verified (p : Program) (mapped : Bool) (m : V) (z : End State) (e : Element) : Prop where
  resolved : Lookup p m
  entry : ReadMarker (initial p m) m
  execution : Runs (p.context mapped) (ops p e) (initial p m) .start z
  finished : Finished p mapped z
  raised : TypedStaticValues.Signal z true
  observed : ReadMarker z.heap p.action.expect
  support : TypedStaticValues.Supported p.batch z.heap e
  allocated : TypedStaticValues.allocated p.batch z.heap e
  bytes : ∀ le, ∃ ys log, Committed (TypedStaticValues.receipt p.batch e) le 3
    z.heap.extra.raw ys [] log

variable {p : Program} {mapped : Bool} {m : V}

theorem checked (ok : check p mapped m = true) :
    ∃ z, ∀ e ∈ p.family.elements true, Verified p mapped m z e := by
  rw [check] at ok
  cases ran : evaluate p mapped m with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    obtain ⟨pair,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,signal⟩ := Bool.and_eq_true_iff.mp pair
    have done : Finished p mapped z := of_decide_eq_true left
    refine ⟨z,fun e member => ?_⟩
    obtain ⟨shape,next⟩ := Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp all e member)
    have len : p.batch.input.size ≤ 10 := by rw [size];decide
    have ready : TypedStaticValues.Supported p.batch z.heap e :=
      ⟨done.2.1.1,len,of_decide_eq_true shape⟩
    have original := TypedArrays.Static.sound (ctx:=p.context mapped)
      (ops:=ops p (TypedStaticValues.reference p.batch)) (n:=60) (h:=initial p m) (p:=.start) ran
    refine ⟨lookup p m,Iteration.Indexed.get_data (initialized p m),
      (agrees p _ _).transport original,done,TypedStaticValues.signal signal,
      Iteration.Indexed.get_data done.2.2.1,ready,ready.allocated,fun le => ?_⟩
    cases hit : normalize e z.heap.extra.raw with
    | none => rw [hit] at next;cases next
    | some ys =>
      have count := TypedStaticValues.extent e ready.bound
      rw [size] at count
      have room : z.heap.extra.raw.length ≤ 3 := by rw [done.2.2.2.2];exact (show 1 ≤ 3 by decide)
      exact ⟨ys,TypedStaticStore.commit (by decide) count room hit le (fun _ bad => by cases bad)⟩

theorem unmodified {z e} (ok : Verified p mapped m z e) (le : Bool) (pick : Encoding) :
    ∃ ys log, Committed (TypedStaticValues.receipt p.batch e) le 3 z.heap.extra.raw ys [] log ∧
      ∀ j, 1 ≤ j →
        (Snapshot.mk (TypedStaticValues.receipt p.batch e) le (replay pick log)).value j =
        (Snapshot.mk (TypedStaticValues.receipt p.batch e) le DataViews.zeros).value j := by
  obtain ⟨ys,log,writes⟩ := ok.bytes le
  refine ⟨ys,log,writes,fun j later => writes.unchanged pick j ?_⟩
  rw [ok.finished.2.2.2.2];exact later
end JsProof.Test262.TypedStaticAbrupt

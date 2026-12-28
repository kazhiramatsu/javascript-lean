import Test262TypedStaticValuesStorage

/-!
The returned identity, byte-backed elements, constructor and
prototype belong to the same target. Early exceptions must precede
the first successful write in this profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValues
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


def Source.stage : Source → Phase
  | .getter _ => .read
  | _ => .put

def Batch.origin (b : Batch) : Phase :=
  match b.mapper with
  | .throwing => .apply
  | _ => b.input.stage

def signalled (z : End State) (test : Bool) :=
  if test then
    match z.heap.extra.error with
    | none => false
    | some id => decide (z.status = .throwValue (.object id) ∧ z.heap.node id = some errorObject)
  else decide (z.status = .typeError ∧ z.heap.extra.error = none)

def Signal (z : End State) (test : Bool) : Prop :=
  if test then
    ∃ id, z.heap.extra.error = some id ∧ z.status = .throwValue (.object id) ∧
      z.heap.node id = some errorObject
  else z.status = .typeError ∧ z.heap.extra.error = none

theorem signal {z : End State} {test : Bool} (ok : signalled z test = true) : Signal z test := by
  cases test with
  | false =>
    change z.status = .typeError ∧ z.heap.extra.error = none
    exact of_decide_eq_true ok
  | true =>
    rw [signalled,ite_eq_left rfl] at ok
    cases found : z.heap.extra.error with
    | none => rw [found] at ok;cases ok
    | some id =>
      rw [found] at ok
      exact ⟨id,found,of_decide_eq_true ok⟩

abbrev complete (b : Batch) (z : End State) (count : Option Nat) : Prop :=
  z.phase = .result ∧ z.status = .normal target ∧
  z.heap.extra.error = none ∧ z.heap.extra.raw.length = b.input.size ∧
  count.getD z.heap.extra.count = z.heap.extra.count

abbrev Check (b : Batch) (z : End State) : Prop :=
  z.heap.extra.made = true ∧ z.heap.extra.bad = false ∧
  z.heap.extra.count = (if b.custom then 1 else 0)

def matchesResult (b : Batch) (z : End State) (e : Element) : Claim → Bool
  | .values xs _ count => decide (complete b z count) && valid z.heap.extra.raw xs e
  | .raises test =>
    decide (z.phase = b.origin ∧ z.heap.extra.raw = []) && signalled z test

def result (b : Batch) (z : End State) (e : Element) :=
  decide (TypedArrayWrite.isBig e = b.g.big) && matchesResult b z e b.claim

inductive Observed (b : Batch) (z : End State) (e : Element) : Claim → Prop where
  | value : complete b z count → Views b z.heap e xs →
      Observed b z e (.values xs checkPrototype count)
  | caught : z.phase = b.origin → z.heap.extra.raw = [] → Signal z test →
      Observed b z e (.raises test)

structure Verified (b : Batch) (z : End State) (e : Element) : Prop where
  resolved : Lookup b
  run : Runs b.context (ops b e) (initial b.input) .start z
  support : Supported b z.heap e
  size : allocated b z.heap e
  valid : Check b z
  post : Observed b z e b.claim

variable {b : Batch} {z : End State} {e : Element}

theorem observed {claim : Claim} (ok : Supported b z.heap e)
    (yes : matchesResult b z e claim = true) : Observed b z e claim := by
  cases claim with
  | values xs proto count =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    have all : complete b z count := of_decide_eq_true left
    exact .value all (views ok all.2.2.2.1 right)
  | raises test =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨phase,empty⟩ := of_decide_eq_true left
    exact .caught phase empty (signal right)

def reference (b : Batch) : Element := if b.g.big then .bigInt64 else .int8

def runBatch (b : Batch) := run b.context (ops b (reference b)) 60 (initial b.input) .start

def check (b : Batch) :=
  decide (b.input.size ≤ 10) &&
  match runBatch b with
  | none => false
  | some z => decide (Check b z) && (b.g.members true).all (result b z)

theorem member {g : Group} {half : Bool} (seen : e ∈ g.members half) :
    e ∈ g.members true := by
  cases g with
  | integers => exact seen
  | direct f =>
    exact (Family.admitted f e true).mpr ⟨((Family.admitted f e half).mp seen).1,.inl rfl⟩
  | floats =>
    cases half with
    | true => exact seen
    | false =>
      cases seen with
      | head => exact .head _
      | tail _ rest =>
        cases rest with
        | head => exact .tail _ (.head _)
        | tail _ no => cases no

theorem certified (yes : check b = true) :
    ∃ z, ∀ half, ∀ e ∈ b.g.members half, Verified b z e := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨bound,yes⟩ := yes
  cases ran : runBatch b with
  | none => rw [ran] at yes;cases yes
  | some z =>
    rw [ran] at yes
    obtain ⟨base,all⟩ := Bool.and_eq_true_iff.mp yes
    have ok : Check b z := of_decide_eq_true base
    refine ⟨z,fun half e seen => ?_⟩
    have each := (Values.checked_all _ _).mp all e (member seen)
    rw [result,Bool.and_eq_true,decide_eq_true_eq] at each
    have support : Supported b z.heap e := ⟨ok.1,bound,each.1⟩
    have first := TypedArrays.Static.sound (ctx:=b.context) (ops:=ops b (reference b))
      (n:=60) (h:=initial b.input) (p:=.start) ran
    exact ⟨lookup b,(compatible support.bound _ _).transport first,support,
      support.allocated,ok,observed support each.2⟩
end JsProof.Test262.TypedStaticValues

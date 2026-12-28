import Test262TypedSetBigIntStep

/-!
Carry the receiver's edit sequence through later calls, including a
caught exception. The readback argument takes a particular element
format so the signed and unsigned programs can have different answers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigInt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

open TypedSetStore (check)

def sequence (e : Element) (n : Nat) : Edits → List Command → Bool
  | _,[] => true
  | old,cmd::rest =>
    match advance e n old cmd with
    | none => false
    | some next => check e (initialCells n) next && sequence e n next rest

def Program.accepts (p : Program) (e : Element) :=
  decide (0 < p.count ∧ p.count ≤ 10) && !p.steps.isEmpty &&
    check e (initialCells p.count) [] && sequence e p.count [] p.steps

inductive Sequence (e : Element) (n : Nat) (f : Factory) : Edits → List Command → Prop
  | done : Sequence e n f old []
  | step : (∀ x, ∃ z, Completed e n old cmd next x z) →
      Concrete (initialCells n) next e f →
      Sequence e n f next rest → Sequence e n f old (cmd::rest)

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  active : p.steps ≠ []
  layout : Representative (ops e p.count) p.count e f
  zeroed : Concrete (initialCells p.count) [] e f
  calls : Sequence e p.count f [] p.steps

variable {p : Program} {e : Element} {f : Factory} {n : Nat} {flags : Features}
  {old : Edits} {cmds : List Command}

theorem size (n : Nat) : (initialCells n).length = n := List.length_replicate

theorem represented (small : n ≤ 10) (allowed : f ∈ factories .mutable flags)
    (exact : check e (initialCells n) old = true) :
    Concrete (initialCells n) old e f := by
  have bound : (initialCells n).length ≤ 10 := by rw [size];exact small
  have limit := Nat.le_trans bound (show 10 ≤ 4096 by decide)
  have valid := TypedStaticStore.length limit e f
  exact ⟨TypedArraySetup.built (TypedStaticStore.sized e limit) allowed,fun _ => TypedSetGate.lookup _ _,
    valid,TypedSetStore.applyAll _ bound valid exact⟩

theorem ordered (small : n ≤ 10) (allowed : f ∈ factories .mutable flags)
    (ok : sequence e n old cmds = true) : Sequence e n f old cmds := by
  induction cmds generalizing old with
  | nil => exact .done
  | cons c cs ih =>
    rw [sequence] at ok
    cases act : advance e n old c with
    | none => rw [act] at ok;cases ok
    | some next =>
      rw [act] at ok
      obtain ⟨exact,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact .step (advanced act) (represented small allowed exact) (ih rest)

theorem visit (seen : e ∈ Family.big.elements true) (allowed : f ∈ factories .mutable flags)
    (ok : p.accepts e = true) : Visit p e f := by
  rw [Program.accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,small⟩,live⟩,initial⟩,all⟩ := ok
  refine ⟨fun empty => ?_,?_,represented small allowed initial,ordered small allowed all⟩
  · rw [empty] at live;cases live
  exact TypedSetPrimitive.represented _ (by decide) seen
    (TypedStaticStore.length (Nat.le_trans small (by decide)) e f)

theorem Completed.readback {x : Number} {z : End State} {cmd : Command} {after : Edits}
    {xs : Column} (did : Completed e n old cmd after x z)
    (want : cmd.answer = .values xs) (cells : Concrete (initialCells n) after e f) (le : Bool) :
    ∃ log, TypedSetStore.Applied (record n e f) le (initialCells n) after log ∧
      TypedSetStore.Readable (record n e f) le xs log := by
  have post := did.post
  rw [want] at post
  cases post with
  | values _ _ _ ok =>
    rw [did.writes] at ok
    have stores := cells.replay le
    rw [size] at stores
    obtain ⟨log,read⟩ := stores
    exact ⟨log,read,ok ▸ read.readable⟩
end JsProof.Test262.TypedSetBigInt

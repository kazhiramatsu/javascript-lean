import Test262TypedSetDetachGeometry

/-!
The second call must also reject before reading the source. A single
conversion can detach either buffer. The failure phase distinguishes
the two TypeErrors even when both sides have length zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetach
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
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
def step (p : Program) (c : Call) (h : Memory) :=
  TypedArrays.Transfer.run c.context (ops p) 14 h .start

def Program.phase (p : Program) : Phase :=
  if p.moment = .source then .source else .target

def Program.calls (p : Program) : Nat := if p.moment = .before then 0 else 1

abbrev Rejected (p : Program) (z : End State) :=
  z.status = .typeError ∧ z.phase = p.phase ∧
  z.heap.extra = ⟨true,p.calls,false,false⟩

def second (p : Program) (h : Memory) :=
  if p.moment = .before then
    match step p p.again h with
    | some t => decide (Rejected p t)
    | none => false
  else true

def verify (p : Program) :=
  decide (p.family ≠ .all ∧ p.count = p.calls) && p.suitable &&
    match step p p.start (initial p) with
    | some z => decide (Rejected p z) && second p z.heap
    | none => false

def Completed (p : Program) :=
  ∃ z, Runs p.start.context (ops p) (initial p) .start z ∧ Rejected p z ∧
    (p.moment = .before → ∃ t, Runs p.again.context (ops p) z.heap .start t ∧ Rejected p t)

inductive All (p : Program) (half : Bool) : List Factory → Prop
  | done : All p half []
  | next : Visits (fun e => Realized p e f ∧ Completed p) (p.family.elements half) →
      All p half fs → All p half (f::fs)

structure Passed (p : Program) : Prop where
  single : p.family ≠ .all
  counter : p.count = p.calls
  checked : Completed p
  complete : ∀ flags : Features, ∀ half, All p half (factories .mutable flags)

theorem executed {p : Program} {c h z} (run : step p c h = some z) :
    Runs c.context (ops p) h .start z :=
  TypedArrays.Transfer.sound (n:=14) run

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨single,counter⟩,fits⟩,ok⟩ := ok
  have ran : Completed p := by
    cases hit : step p p.start (initial p) with
    | none => rw [hit] at ok;cases ok
    | some z =>
      rw [hit] at ok
      obtain ⟨first,next⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨z,executed hit,of_decide_eq_true first,?_⟩
      intro before
      rw [second,ite_eq_left before] at next
      cases more : step p p.again z.heap with
      | none => rw [more] at next;cases next
      | some t =>
        rw [more] at next
        exact ⟨t,executed more,of_decide_eq_true next⟩
  refine ⟨single,counter,ran,fun flags half => ?_⟩
  have run : ∀ fs : List Factory, (∀ f ∈ fs, f ∈ factories .mutable flags) → All p half fs := by
    intro fs allowed
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g hit => allowed g (.tail _ hit))
      intro e seen
      exact ⟨realized single fits seen (allowed f (.head _)),ran⟩
  exact run _ (fun _ hit => hit)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetDetach

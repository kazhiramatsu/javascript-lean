import Test262TypedStaticValuesResult

/-!
Ordered certificate for direct and helper calls. Factory wrappers
are passed to the callback but never called in this fragment. A single
abstract post-state per block is linked to every actual typed layout.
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


inductive VisitsAll (b : Batch) (z : End State) (half : Bool) : List Factory → Prop where
  | done : VisitsAll b z half []
  | next : Visits (Verified b z) (b.g.members half) →
      VisitsAll b z half fs → VisitsAll b z half (f::fs)

def Completed (b : Batch) : Prop :=
  ∃ z, ∀ flags : Features, ∀ half, VisitsAll b z half (b.g.factories flags)

inductive Sequence : Program → Prop where
  | done : Sequence []
  | next : Completed b → Sequence bs → Sequence (b::bs)

structure Passed (p : Program) : Prop where
  nonempty : p ≠ []
  ordered : Sequence p

def verify (p : Program) := !p.isEmpty && p.all check

theorem completed {b : Batch} (ok : check b = true) : Completed b := by
  obtain ⟨z,all⟩ := certified ok
  refine ⟨z,fun flags half => ?_⟩
  induction b.g.factories flags with
  | nil => exact .done
  | cons _ _ ih => exact .next (TypedArrayFamily.visits_iff.mpr (all half)) ih

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨?_,?_⟩
  · intro empty
    have any := ok.1
    rw [empty] at any;cases any
  · have checks := ok.2
    clear ok
    induction p with
    | nil => exact .done
    | cons b bs ih =>
      rw [List.all_cons,Bool.and_eq_true] at checks
      exact .next (completed checks.1) (ih checks.2)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedStaticValues

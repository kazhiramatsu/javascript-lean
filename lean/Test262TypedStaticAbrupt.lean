import Test262TypedStaticAbruptResult

/-!
An iterator source is collected before either conversion pass.
The source and the throwing object are retained between calls.
Only the heap marker survives from the first run. Each destination,
iterator cursor and error object is private to its call.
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

def verify (p : Program) :=
  check p p.action.needsMap p.action.starts &&
  if p.action.needsMap then check p false p.action.expect else true

structure Repeated (p : Program) (e : Element) : Prop where
  first : ∃ z, Verified p p.action.needsMap p.action.starts z e
  next : p.action.needsMap = true → ∃ z, Verified p false p.action.expect z e

def Passed (p : Program) :=
  ∀ half, Visits (Repeated p) (p.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨z,first⟩ := checked one
  intro half
  refine TypedArrayFamily.visits_iff.mpr ?_
  intro e seen
  have hit := (Family.admitted p.family e true).mpr
    ⟨((Family.admitted p.family e half).mp seen).1,.inl rfl⟩
  refine ⟨⟨z,first e hit⟩,fun again => ?_⟩
  rw [ite_eq_left again] at two
  obtain ⟨next,second⟩ := checked two
  exact ⟨next,second e hit⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedStaticAbrupt

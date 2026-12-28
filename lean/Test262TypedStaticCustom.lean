import Test262TypedStaticCustomReuse

/-!
All mutable constructor factories run in the helper's order. Short
return tests do not exclude immutable helpers at the source, so host
support is a premise on the requested schedule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustom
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

inductive Sequence (p : Program) (f : Factory) (e : Element) : List Epoch → Prop
  | done : Sequence p f e []
  | next : Reused t p.family p.short e f → Sequence p f e ts → Sequence p f e (t::ts)

inductive All (p : Program) (half : Bool) : List Factory → Prop
  | done : All p half []
  | next : Visits (fun e => Sequence p f e p.tasks) (p.family.elements half) →
      All p half fs → All p half (f::fs)

def verify (p : Program) := !p.tasks.isEmpty && p.tasks.all fun t => t.good p.family p.short

structure Passed (p : Program) : Prop where
  live : p.tasks ≠ []
  visits : ∀ flags : Features, (p.short = true → flags.immutable = false) →
    ∀ half, All p half (schedule p.short flags)

theorem sequence {p : Program} {flags : Features} {f : Factory} {e : Element} {ts : List Epoch}
    (ok : (ts.all fun t => t.good p.family p.short) = true)
    (seen : e ∈ p.family.elements true) (selected : f ∈ factories .mutable flags) :
    Sequence p f e ts := by
  induction ts with
  | nil => exact .done
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (reused ok.1 seen selected) (ih ok.2)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  obtain ⟨live,tests⟩ := ok
  refine ⟨?_,fun flags supported half => ?_⟩
  · intro eq
    rw [eq] at live;cases live
  rw [mutable supported]
  have run : ∀ fs : List Factory, (∀ f ∈ fs, f ∈ factories .mutable flags) → All p half fs := by
    intro fs allowed
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g hit => allowed g (.tail _ hit))
      intro e seen
      have member := (Family.admitted p.family e true).mpr
        ⟨((Family.admitted p.family e half).mp seen).1,.inl rfl⟩
      exact sequence tests member (allowed f (.head _))
  exact run _ (fun _ seen => seen)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedStaticCustom

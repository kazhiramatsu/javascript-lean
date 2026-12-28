import Test262TypedSetGateResult

/-!
The constructor helper loops over mutable factories first and then
over the available element types. Calls in one sequence share ordinary
source definitions. All exceptions are caught before any mutation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGate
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
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

inductive Sequence (p : Program) (f : Factory) (e : Element) : List Call → Prop
  | done : Sequence p f e []
  | next : Completed p.family p.setup e f c → Sequence p f e cs → Sequence p f e (c::cs)

inductive All (p : Program) (half : Bool) : List Factory → Prop
  | done : All p half []
  | next : Visits (fun e => Sequence p f e p.calls) (p.family.elements half) →
      All p half fs → All p half (f::fs)

structure Passed (p : Program) : Prop where
  nonempty : p.calls ≠ []
  single : p.family ≠ .all
  complete : ∀ flags : Features, ∀ half, All p half (factories .mutable flags)

def verify (p : Program) :=
  !(p.calls.isEmpty) && decide (p.family ≠ .all) && p.calls.all (test p.family p.setup)

theorem sequence {p : Program} {f : Factory} {e : Element} {cs : List Call}
    {flags : Features} {half : Bool} (single : p.family ≠ .all)
    (ok : cs.all (test p.family p.setup) = true)
    (seen : e ∈ p.family.elements half) (selected : f ∈ factories .mutable flags) :
    Sequence p f e cs := by
  induction cs with
  | nil => exact .done
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (completed single ok.1 seen selected) (ih ok.2)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨live,single⟩,tests⟩ := ok
  refine ⟨?_,single,fun flags half => ?_⟩
  · intro bad
    rw [bad] at live;cases live
  have run : ∀ fs : List Factory, (∀ f ∈ fs, f ∈ factories .mutable flags) → All p half fs := by
    intro fs allowed
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g hit => allowed g (.tail _ hit))
      intro e seen
      exact sequence single tests seen (allowed f (.head _))
  exact run _ (fun _ hit => hit)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetGate

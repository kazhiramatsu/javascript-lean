import Test262TypedCopyOffsetObserve
import Test262TypedSpan

/-!
Run the explicitly mutable factory selection. Device feature
availability, Float16 support and byte order are all parameters.
The expectation for each view is tied to a single updated store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Span Bound)
open TypedArrays.Ranges (Request Plan prepare copy live translate Changed Runs)
open ArrayRange (Copy)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)

open TypedStaticStore (record layout)
open TypedArrays.Region (Input Constructed)
open TypedArrays.Ranges (copy25 copy26 copy_placed stable_transfer)
open TypedSetCopy (Contents)
open TypedRange (Indexed coordinates machine start operations ordinary)

def verify (p : Program) :=
  (TypedRange.supported .numeric p.input && decide (1≤p.input.length)) &&
  answered p (prepare (machine .numeric (size p)) start p.request)

def Executed (p : Program) (f : Factory) (e : Element) : Prop :=
  Created p.input.length e f ∧ Resolved p.input.length e f ∧
  ∀ le, ∃ h c t,
    TypedSetTables.Initialized .factory p.input e f le h ∧
    Runs (operations (fun _ => (aliasView p e f).length) ordinary false)
      start p.request (.normal (.copyWithin c (size p)),t) ∧
    ChangedBoth p e f le h (copy (aliasView p e f).view c (size p) h) c

theorem executed {p : Program} {f : Factory} {e : Element} {half : Bool} {flags : Features}
    (ok : verify p = true) (visit : f ∈ factories .mutable flags)
    (member : e ∈ Family.numeric.elements half) : Executed p f e := by
  obtain ⟨init,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨supported,bound⟩ := Bool.and_eq_true_iff.mp init
  have inside := of_decide_eq_true bound
  obtain ⟨_,small⟩ := TypedRange.stock supported member visit false
  refine ⟨created inside small.small e visit,resolved inside e f,fun le => ?_⟩
  obtain ⟨h,built⟩ := TypedRange.stock supported member visit le
  cases ready : prepare (machine .numeric (size p)) start p.request with
  | none => rw [ready] at checked;cases checked
  | some out =>
    rw [ready] at checked
    obtain ⟨endState,t⟩ := out
    cases endState with
    | normal plan =>
      cases plan with
      | copyWithin c n =>
        obtain ⟨sizes,reads⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨rfl,whole,same,part⟩ := of_decide_eq_true sizes
        refine ⟨h,c,t,built,?_,changed built inside whole same part reads⟩
        have length : (aliasView p e f).length = some (size p) := count inside e f
        rw [length]
        exact TypedArrays.Ranges.runs_iff.mp ready
      | fill => cases checked
    | _ => cases checked

def Passed (p : Program) : Prop :=
  ∀ flags : Features, ∀ half,
    TypedSpan.Every (fun f => Visits (Executed p f) (Family.numeric.elements half))
      (factories .mutable flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  intro flags half
  apply TypedSpan.every
  intro f visit
  exact TypedArrayFamily.visits_iff.mpr (fun _ hit => executed ok visit hit)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedCopyOffset

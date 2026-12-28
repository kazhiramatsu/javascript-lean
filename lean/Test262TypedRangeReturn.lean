import Test262TypedRangeReturnShadow

/-!
The passthrough filter visits each prototype once. In ordinary
factory mode each pair has fresh, local receiver identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

open TypedCallbackLength (Shadow Installation installation)
open TypedColumn (Writes Normalized)
open TypedRange (bounded)
open TypedRangeDetach (Prepared ready active)
open DataViews (History Admits replay)

open TypedRange (Sequence sequence)

def verify (p : Program) := !p.rows.isEmpty && p.rows.all (fun r => r.check p.family)

def Program.factories (p : Program) (flags : Features) :=
  if p.hidden then flags.direct else TypedArraySetup.factories .mutable flags

def Visit (p : Program) (e : Element) (f : Factory) :=
  (p.hidden = true → f = .passthrough ∧ Poisoned e) ∧
    Sequence (fun r => r.passed p.family e f) p.rows

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  all : ∀ flags half, Sequence
    (fun f => Visits (Visit p · f) (p.family.elements half)) (p.factories flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨nonempty,every⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,fun flags half => sequence (fun f selected => TypedArrayFamily.visits_iff.mpr ?_)⟩
  · intro empty;rw [empty] at nonempty;cases nonempty
  intro e seen
  have direct : p.hidden = true → f = .passthrough := by
    intro hidden
    rw [Program.factories,ite_eq_left hidden,flags.only_passthrough] at selected
    cases selected with
    | head => rfl
    | tail _ absurd => cases absurd
  have active : f ∈ factories .mutable flags := by
    cases mode : p.hidden with
    | false => rw [Program.factories,ite_eq_right (Bool.eq_false_iff.mp mode)] at selected;exact selected
    | true =>
      rw [direct mode]
      obtain ⟨a,b,c⟩ := flags;cases a <;> cases b <;> cases c <;> decide
  exact ⟨fun hidden => ⟨direct hidden,poisoned _⟩,
    sequence fun r inRows => row ((checked_all _ _).mp every r inRows) seen active⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRangeReturn

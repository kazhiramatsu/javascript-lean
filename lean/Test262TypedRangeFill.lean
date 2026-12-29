import Test262TypedRangeFillObserve

/-!
End-to-end verification over each requested family with all
factory visits and source rows in source order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeFill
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
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

open TypedRange (bounded digit supported machine)
open TypedSetStore (Edits Edit image Applied)
open TypedColumn (lane normalize)
open DataViews (History Admits replay)

open TypedRange (Sequence sequence)

def verify (p : Program) :=
  !p.rows.isEmpty && p.rows.all (fun r => r.check p.family)

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  rows : Roster p.family (fun e f => Sequence (fun r => Visit r p.family e f) p.rows)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨nonempty,condition⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,roster fun _ _ _ seen _ made => sequence fun r hit =>
    visit ((checked_all _ _).mp condition r hit) seen made⟩
  intro empty
  rw [empty] at nonempty
  cases nonempty

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRangeFill

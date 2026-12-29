import Test262TypedSortRead

/-!
For each actual receiver, validate the method, decode its byte image,
certify the stable order and write back to the same storage. Two successive
sorts share one actual byte history.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedColumn (Built witness ready)
open TypedChange (Gathered)
open TypedArrayIndex (Sample)
open ArraySort (Keyer SortKey)
open TypedArrays.Order (order)
open TypedArrays.Species (big)
def verify (area : Area) (p : Program) :=
  decide (area = p.area ∧ p.batches.isEmpty = false) && p.batches.all Batch.valid

structure Passed (area : Area) (p : Program) : Prop where
  selected : area = p.area
  present : p.batches.isEmpty = false
  all : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun b => Checked b flags half le) p.batches

theorem verified {p : Program} {area : Area} (ok : verify area p = true) : Passed area p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,fun _ off _ _ => every fun _ mem =>
    checked ((checked_all _ _).mp ok.2 _ mem) off _ _⟩

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSort

import Test262TypedSetContentVisit

/-!
The outer activation is shared across every visit of the inner helper,
including the source's byte snapshot. The order is factory-major on
both axes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetContent
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (Initialized transferred Transferred)
open TypedArrays.Transfer (offset_normal target_live typed_source mismatch)

inductive Roster (visit : Element → Factory → Prop) (kinds : List Element) :
    List Factory → Prop where
  | done : Roster visit kinds []
  | next : Visits (visit · f) kinds → Roster visit kinds rest → Roster visit kinds (f::rest)

theorem roster {visit : Element → Factory → Prop} {kinds : List Element} {fs : List Factory}
    (every : ∀ e ∈ kinds, ∀ f ∈ fs, visit e f) : Roster visit kinds fs := by
  induction fs with
  | nil => exact .done
  | cons f fs ih =>
    refine .next (TypedArrayFamily.visits_iff.mpr ?_)
      (ih fun _ seen _ hit => every _ seen _ (.tail _ hit))
    exact fun _ seen => every _ seen f (.head _)

def Nested (p : Program) (flags : Features) (half : Bool) (e : Element) (f : Factory) :=
  ∀ le, ∃ src, Initialized .factory [p.value] e f le src ∧
    Roster (fun d g => Visit p e d f g le src) (p.mode.target.elements half) flags.factories

def Passed (p : Program) :=
  ∀ flags : Features, Environment p flags → ∀ half,
    Roster (Nested p flags half) (p.mode.source.elements half) (factories .mutable flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  intro flags env half
  refine roster (fun e seen f hit le => ?_)
  obtain ⟨src,fromSource⟩ := input ok seen hit le
  exact ⟨src,fromSource,roster fun _ chosen _ made => one ok env seen fromSource chosen made⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetContent

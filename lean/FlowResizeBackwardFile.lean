import FlowResizeBackwardRows
import FlowTypedGetterView
import FlowResizeLengthCreate

/-! Initial construction of each length-tracking view is followed by
the same parsed row list. Constructors and byte orders stay independent. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBackward
open TypedRABBackward (Row view)
open IteratorResize (owner span)
open TypedArrayResize (format)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABBackward.Program} {e : Element} {le : Bool} {b t full middle : Block} {r : Row}
  {xs ys : List Row} {h u : Bytes} {n v k : Nat}
open TypedRABBackward (Tokens lexAll parse verify)
open TypedArrayFamily (Family Features Visits visits_iff)

def Made (p : TypedRABBackward.Program) (e : Element) :=
  Trace (ResizeLength.build ⟨0,none⟩ e 0 false 0 owner)
    () (.ok (view.record e (p.zero e))) ()

theorem made_iff : Made p e ↔ Objects.TypedArrays.Region.Constructed (TypedRABBackward.openView e)
    owner () (.ok (view.record e (p.zero e)),()) :=
  ResizeLength.build_iff (s:=⟨0,none⟩) (e:=e) (n:=0) (fixed:=false) (id:=0)

structure Complete (p : TypedRABBackward.Program) (le : Bool) (e : Element) : Prop where
  width : TypedGetterComposition.Metadata e "BYTES_PER_ELEMENT" (TypedArrayBrands.number e.bytes)
  opened : Made p e
  initialization : (p.zero e).size = 0
  observed : ∃ t, Rows p e le (p.zero e) p.rows t

theorem complete_iff : Complete p le e ↔ TypedRABBackward.Complete p le e :=
  ⟨fun h => ⟨TypedGetterComposition.width_iff.mp h.width,made_iff.mp h.opened,
      h.initialization,rows_iff.mp h.observed⟩,
   fun h => ⟨TypedGetterComposition.width_iff.mpr h.width,made_iff.mpr h.view,
      h.initialization,rows_iff.mpr h.observed⟩⟩

def Checked (p : TypedRABBackward.Program) :=
  ∀ flags : Features, ∀ enabled le,
    flags.direct = [.passthrough] ∧ Visits (Complete p le) (Family.numeric.elements enabled)

theorem checked_iff : Checked p ↔ TypedRABBackward.Passed p :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => and_congr Iff.rfl
    ⟨fun h => visits_iff.mpr fun e m => complete_iff.mp (visits_iff.mp h e m),
     fun h => visits_iff.mpr fun e m => complete_iff.mpr (visits_iff.mp h e m)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABBackward.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABBackward.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeBackward

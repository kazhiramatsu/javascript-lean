import FlowResizeZeroChoice
import FlowResizeZeroDelivery
import FlowResizeSpanCast
import FlowResizeStableTyped
import FlowTypedWindowRefresh

/-! Snapshot the length for start conversion, then issue the original
element request to the selected constructor and reload an empty source. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open TypedRABZero (ops moved span change)
open TypedSpeciesComposition (returning returning_ok)
open TypedWindowComposition (find find_iff Inherited)
open TypedRABSpan (request)
open Objects.TypedArrays.Window (Invoked)

def invoke (c : Choice) (e k : Element) (n i : Nat) :=
  Flow.TypedWindows.invoke (ops c e k (n-i)) fire
    (returning c.ctor (.size (n-i)) (fresh k (n-i)) c.allocate) (source e n) (span n i)

theorem invoked_iff :
    Trace (invoke c e k n i) c.home (.normal (moved e k n i)) c.after ↔
    Invoked (ops c e k (n-i)) (source e n) (span n i) c.home (.normal (moved e k n i),c.after) :=
  Flow.TypedWindows.invoked (ops:=ops c e k (n-i)) dispatches
    (returning_ok c.ctor (.size (n-i)) (fresh k (n-i)) c.allocate)

structure Call (e k : Element) (c : Choice) (n i : Nat) : Prop where
  method : Trace (find e .slice) () () () ∧ Inherited ⟨e,0,none⟩ .slice
  validated : Trace (ResizeStable.validate (source e n)) () (.normal (source e n)) ()
  valueOf : ResizeSpan.Converted (change i)
  startAt : ResizeSpan.Captured (change i) (source e n)
    (request .slice n (.first .omitted)) (span n i)
  selected : Applied c
  invoked : Trace (invoke c e k n i) c.home (.normal (moved e k n i)) c.after

theorem liftCall (p : TypedRABZero.Step e k c le n i x b t) :
    Call e k c n i :=
  ⟨(find_iff (l:=⟨e,0,none⟩) (method:=.slice)).mpr p.method,ResizeStable.validate_iff.mpr p.validated,
   ResizeSpan.converted_iff.mpr p.valueOf,ResizeSpan.captured_iff.mpr p.startAt,
   applied_iff.mpr p.selected,invoked_iff.mpr p.invoked⟩

end JsProof.Test262.ResizeZero

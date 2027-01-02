import FlowTypedCopyOffsetView
import FlowResizeRangesBoth

/-! Shift the live placement proof back to the base view. Every byte
in the leading element remains unchanged in either byte order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffsetComposition
open TypedCopyOffset (base aliasView second arguments size heap receiver)
open TypedArrayStates (targetId bufferId)
open TypedArrayFamily (Factory Family Features Visits)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.ArrayRange (Copy)
open TypedStaticStore (record)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {n : Nat} {p : TypedCopyOffset.Program} {e : Element} {f : Factory} {c : Copy}
  {le : Bool} {h t : Bytes}
open Objects.TypedArrays.Ranges (Changed translate live translated retained)
open Objects.TypedArrays.Transfer (lane)
open ResizeRanges (Both)

theorem shifted (move : Both (aliasView p e f).view c (size p) h t) :
    Changed (base p e f).view (translate 1 c) h (live c (size p)) t :=
  translated (cut:=TypedCopyOffset.cut p.input.length f) move.changed

theorem leading (move : Both (aliasView p e f).view c (size p) h t) :
    (lane (base p e f).view le 0).read t = (lane (base p e f).view le 0).read h :=
  retained (shifted move) le (.inl (Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Nat.le_add_right 1 c.target)))

end JsProof.Test262.TypedCopyOffsetComposition

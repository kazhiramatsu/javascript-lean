import FlowTypedRangeEdition

/-! Compare the two algorithms on exactly the same backing bytes,
request and available length. A shared result determines the placement
of the live lanes in both executions, including the truncated case. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeRanges
open Objects.TypedArrays (View)
open Objects.TypedArrays.Ranges (copy25 copy26 Changed live)
open Flow.TypedRanges (Moves walk25 walk26 walk25_iff walk26_iff lanes26)
open Objects.ArrayRange (Copy)
open Objects.DataViews (Bytes)
variable {v : View} {c : Copy} {n : Nat} {h t : Bytes}

def Both (v : View) (c : Copy) (len : Nat) (h t : Bytes) :=
  Moves (walk25 v c len) h t ∧ Moves (walk26 v c len) h t

theorem both_iff :
    Both v c n h t ↔ copy25 v c n h = t ∧ copy26 v c n h = t :=
  and_congr walk25_iff walk26_iff

theorem Both.changed (ok : Both v c n h t) : Changed v c h (live c n) t :=
  lanes26 ok.2

end JsProof.Test262.ResizeRanges

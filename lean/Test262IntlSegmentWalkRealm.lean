import Test262IntlSegmentsRealm
import ObjectStringConversion

/-!
Connect strings to the ordinary Segmenter instance and Segments slots. A second call on the same instance allocates a distinct object, retaining the first record. A natural in-range index reaches the boundary finder unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentWalk
open Values Objects


open IntlSegments
open Intl.Segments (Boundary brand segment created inside)

def more (s : Text) := Intl.Segments.make segmentsProto segmenterId s ready

def both (a b : Text) : Intl.Segments.Storage :=
  fun i => if i = segmentsId then storage a i else (more b).2.2 i

def Again (a b : Text) :=
  let (v,l,slots') := more b
  Intl.Segments.segment segmentsProto slots (.object segmenterId) (.primitive (.text b)) ready toText =
    some (Completion.normal (v,slots'),l) ∧
  v ≠ current ∧ brand (both a b) current = some (IntlSegments.input a) ∧
  brand (both a b) v = some (IntlSegments.input b)

theorem again (a b : Text) : Again a b := by
  have made := created (s:=b) (h:=ready) (u:=ready) (input:=.primitive (.text b))
    (convert:=toText) segmentsProto (createdHere a).initialized rfl
  refine ⟨made.1,?_,(createdHere a).data,made.2.2⟩
  change (Value.object 17) ≠ .object 16
  intro bad
  cases bad

def convert : Intl.Segments.ToNumber Unit
  | h,.primitive (.number n) => some (.normal n,h)
  | _,_ => none

def Visits (s : Text) := ∀ n, n < s.length → ∀ (locate : Boundary Unit),
  Intl.Segments.containing (storage s) current (.primitive (.number (.ofNat n))) ready
    convert locate = locate (IntlSegments.input s) n ready

theorem visits {s} (ok : Text.Representable s) : Visits s := by
  intro n lt locate
  have bound : n ≤ 2^53 := Nat.le_trans (Nat.le_of_lt lt) (Nat.le_trans ok.2 (by decide))
  exact inside (createdHere s).data (n:=Number.ofNat n) (convert:=convert)
    (h:=ready) (t:=ready) rfl (ArraySearch.trunc_nat bound) lt locate

end JsProof.Test262.IntlSegmentWalk

import Test262UriWriteHelper

/-!
Universal source calculations for each non-ASCII BMP scalar and every valid surrogate pair. The pair computation uses ordered Number subtractions and additions and the exact 1024 scale factor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriWrite
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape)
open UriEncode (Spelled cont trail two three four)
open UriBits (Extract extract)
open UriSurrogates (Make make_one make_two encoder indexed array)
open UriLiteral (Call)
open UriOctets (Val num op Exact Formatted format left right)
open NumericSpaces (Steps)

def point (u v : Nat) := op .add
  (op .add (op .mul (op .sub (num u) (num 0xD800)) (num 1024))
    (op .sub (num v) (num 0xDC00))) (num 65536)

theorem point_exact (good : Text.SurrogatePair u v) : Exact (point u v) (Text.pairPoint u v) := by
  have hi := (Text.pairPoint_range good).2
  have bound := Nat.le_trans (Nat.le_of_lt hi) (by decide : 0x110000 ≤ 2^53)
  unfold Text.pairPoint at bound
  have high := Exact.literal (Nat.le_trans (Nat.le_of_lt good.2.1) (by decide : 0xDC00 ≤ 2^53))
  have low := Exact.literal (Nat.le_trans (Nat.le_of_lt good.2.2.2) (by decide : 0xE000 ≤ 2^53))
  have a := high.subtract (.literal (by decide : 0xD800 ≤ 2^53)) good.1
  have b := low.subtract (.literal (by decide : 0xDC00 ≤ 2^53)) good.2.2.1
  have scaled := a.multiply (.literal (by decide : 1024 ≤ 2^53)) (left (left bound))
  exact (scaled.add b (left bound)).add (.literal (by decide : 65536 ≤ 2^53)) bound

theorem unit_code (m : Mode) (lo : 128 ≤ cp) (hi : cp < 65536) (ordinary : UriEncode.ordinary cp)
    (out : Spelled cp t) : UriEncode.Encodes m [cp] (.normal t) := by
  have raw : UriEncode.plain m cp = false := by
    rw [UriEncode.plain,decide_eq_false (Nat.not_lt_of_ge lo),Bool.false_and]
  have one := UriEncode.one hi ordinary (UriEncode.Encodes.done (m:=m))
  rw [UriEncode.single,ite_eq_right (by rw [raw];decide),out.output,UriCodec.prepend,List.append_nil] at one
  exact one

def Small (m : Mode) (u : Nat) := Compared m (bytes2 (num u)) [u] (two u)
def Medium (m : Mode) (u : Nat) := Compared m (bytes3 (num u)) [u] (three u)

structure Pair (m : Mode) (u v : Nat) : Prop where
  exactPoint : Exact (point u v) (Text.pairPoint u v)
  body : Compared m (bytes4 (point u v)) [u,v] (four (Text.pairPoint u v))

theorem short (m : Mode) (lo : 128 ≤ u) (hi : u < 2048) : Small m u := by
  have fits : u < 65536 := Nat.lt_trans hi (by decide)
  have x := Exact.literal (Nat.le_trans (Nat.le_of_lt hi) (by decide : 2048 ≤ 2^53))
  exact compared (helpers2 x hi) (by exact (by decide : 2 ≤ 4)) (make_one fits)
    (unit_code m lo fits (Or.inl (Nat.lt_trans hi (by decide))) (.twoOctets lo hi))

theorem medium (m : Mode) (lo : 2048 ≤ u) (hi : u < 65536) (ordinary : UriEncode.ordinary u) :
    Medium m u := by
  have x := Exact.literal (Nat.le_trans (Nat.le_of_lt hi) (by decide : 65536 ≤ 2^53))
  exact compared (helpers3 x hi) (by exact (by decide : 3 ≤ 4)) (make_one hi)
    (unit_code m (Nat.le_trans (by decide) lo) hi ordinary (.threeOctets lo hi ordinary))

theorem pair (m : Mode) (good : Text.SurrogatePair u v) : Pair m u v := by
  have inRange := Text.pairPoint_range good
  have pointEq := point_exact good
  have main := UriEncode.joined good (UriEncode.Encodes.done (m:=m))
  rw [(Spelled.fourOctets inRange.1 inRange.2).output,UriCodec.prepend,List.append_nil] at main
  exact ⟨pointEq,compared (helpers4 pointEq inRange.2) (by exact (by decide : 4 ≤ 4))
    (make_two (Nat.lt_trans good.2.1 (by decide)) (Nat.lt_trans good.2.2.2 (by decide))) main⟩

end JsProof.Test262.UriWrite

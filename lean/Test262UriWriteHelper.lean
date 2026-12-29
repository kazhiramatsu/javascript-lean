import Test262UriWriteByte

/-!
Helpers are called from low to high octet. The source concatenates the results in reverse order. This order matters for supplementary pairs. The independent encoder derivation and its decoder inverse refer to that same spelling.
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

inductive Helpers : List Val → Text → Prop where
  | nil : Helpers [] []
  | next (first : Printed v n) (rest : Helpers vs t) : Helpers (v::vs) (t ++ escape n)

theorem Helpers.stable (run : Helpers vs s) : UriAscii.Stable s := by
  induction run with
  | nil => intro _ h;cases h
  | next first _ ih => exact ih.append first.upper

theorem Helpers.length (run : Helpers vs s) : s.length = vs.length*3 := by
  induction run with
  | nil => rfl
  | next first _ ih =>
    rw [List.length_append,ih,List.length_cons,Nat.succ_mul]
    rfl

theorem Helpers.unique (first : Helpers vs a) (other : Helpers vs b) : a = b := by
  induction first generalizing b with
  | nil => cases other;rfl
  | next x xs ih =>
    cases other with
    | next y ys =>
      have scaled := Prod.mk.inj (Option.some.inj (x.number.units.symm.trans y.number.units))
      have eq := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) scaled.2
      rw [ih ys,eq]

def bytes2 (v : Val) := [low v,octet v 192 0x07C0 64]
def bytes3 (v : Val) := [low v,octet v 128 0x0FC0 64,octet v 224 0xF000 4096]
def bytes4 (v : Val) := [low v,octet v 128 0x0FC0 64,octet v 128 0x3F000 4096,
  octet v 240 0x1C0000 262144]

theorem helpers2 (x : Exact v cp) (hi : cp < 2048) : Helpers (bytes2 v) (two cp) :=
  .next (final_byte x (Nat.lt_trans hi (by decide))) (.next (lead2 x hi) .nil)

theorem helpers3 (x : Exact v cp) (hi : cp < 65536) : Helpers (bytes3 v) (three cp) :=
  .next (final_byte x (Nat.lt_trans hi (by decide)))
    (.next (second_byte x (Nat.lt_trans hi (by decide))) (.next (lead3 x hi) .nil))

theorem helpers4 (x : Exact v cp) (hi : cp < 0x110000) : Helpers (bytes4 v) (four cp) :=
  .next (final_byte x hi) (.next (second_byte x hi) (.next (third_byte x hi) (.next (lead4 x hi) .nil)))

structure Compared (m : Mode) (vs : List Val) (s t : Text) : Prop where
  helpers : Helpers vs t
  string : Make s
  encoded : Call (encoder m) s (.normal t)
  uppercase : Strings.Casing.Direct .upper t t
  inverse : Call (UriSurrogates.decoder m) t (.normal s)

theorem compared (helper : Helpers vs t) (few : vs.length ≤ 4) (input : Make s)
    (algorithm : UriEncode.Encodes m s (.normal t)) : Compared m vs s t := by
  have limit : t.length ≤ 9007199254740991 := by
    rw [helper.length]
    exact Nat.le_trans (Nat.mul_le_mul_right 3 few) (by decide)
  have upper := helper.stable.direct limit
  exact ⟨helper,input,UriSurrogates.encoded input.valid upper.1 algorithm,upper,
    UriSurrogates.decoded upper.1 input.valid (algorithm.inverse rfl)⟩

end JsProof.Test262.UriWrite

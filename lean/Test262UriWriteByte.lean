import Test262UriOctetsCount

/-!
The expected octets are computed in reverse order by AND and division. Each masked operand, quotient, addition, helper result and uppercase spelling is certified independently of encodeURI.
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

structure Printed (expr : Val) (n : Nat) : Prop where
  number : Exact expr n
  call : Formatted n
  upper : UriAscii.Stable (escape n)

def low (v : Val) := op .add (num 128) (op .band v (num 63))

def octet (v : Val) (base bits scale : Nat) :=
  op .add (num base) (op .div (op .band v (num bits)) (num scale))

theorem printed (x : Exact v y) (fits : base+y < 256) :
    Printed (op .add (num base) v) (base+y) := by
  have small := Nat.le_trans (Nat.le_of_lt fits) (by decide : 256 ≤ 2^53)
  exact ⟨(Exact.literal (left small)).add x small,format fits,UriAscii.escape_stable fits⟩

theorem room (hi : cp < 0x110000) : cp < 2^31 := Nat.lt_trans hi (by decide)

theorem final_byte (x : Exact v cp) (hi : cp < 0x110000) : Printed (low v) (cont cp) := by
  have band := UriBits.extracted (off:=0) (width:=6) (room hi) (by decide)
  rw [UriBits.low_extract] at band
  exact printed (x.low band) (Nat.lt_trans (UriEncode.cont_range _).2 (by decide))

theorem second_byte (x : Exact v cp) (hi : cp < 0x110000) :
    Printed (octet v 128 0x0FC0 64) (cont (cp/64)) := by
  have part := UriBits.extracted (off:=6) (width:=6) (room hi) (by decide)
  rw [UriBits.extract_eq,UriBits.field] at part
  exact printed (x.high part) (Nat.lt_trans (UriEncode.cont_range _).2 (by decide))

theorem third_byte (x : Exact v cp) (hi : cp < 0x110000) :
    Printed (octet v 128 0x3F000 4096) (cont (cp/64/64)) := by
  have part := UriBits.extracted (off:=12) (width:=6) (room hi) (by decide)
  rw [UriBits.extract_eq,UriBits.field,show 2^12 = 64*64 from rfl,← Nat.div_div_eq_div_mul] at part
  exact printed (x.high part) (Nat.lt_trans (UriEncode.cont_range _).2 (by decide))

theorem lead2 (x : Exact v cp) (hi : cp < 2048) :
    Printed (octet v 192 0x07C0 64) (192+cp/64) := by
  have part := UriBits.extracted (off:=6) (width:=5) (Nat.lt_trans hi (by decide)) (by decide)
  rw [UriBits.top 6 5 hi] at part
  have lt : cp/64 < 32 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr hi
  exact printed (x.high part) (Nat.lt_trans (Nat.add_lt_add_left lt 192) (by decide))

theorem lead3 (x : Exact v cp) (hi : cp < 65536) :
    Printed (octet v 224 0xF000 4096) (224+cp/64/64) := by
  have part := UriBits.extracted (off:=12) (width:=4) (Nat.lt_trans hi (by decide)) (by decide)
  rw [UriBits.top 12 4 hi,show 2^12 = 64*64 from rfl,← Nat.div_div_eq_div_mul] at part
  have lt : cp/64/64 < 16 := by
    rw [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (by decide : 0 < 64*64)]
    exact hi
  exact printed (x.high part) (Nat.lt_trans (Nat.add_lt_add_left lt 224) (by decide))

theorem lead4 (x : Exact v cp) (hi : cp < 0x110000) :
    Printed (octet v 240 0x1C0000 262144) (240+cp/64/64/64) := by
  have part := UriBits.extracted (off:=18) (width:=3) (room hi) (by decide)
  have bound : cp < 2^(18+3) := Nat.lt_trans hi (by decide)
  rw [UriBits.top 18 3 bound,show 2^18 = (64*64)*64 from rfl,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul] at part
  have lt : cp/64/64/64 < 8 := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
      Nat.div_lt_iff_lt_mul (by decide : 0 < 64*64*64)]
    exact bound
  exact printed (x.high part) (Nat.lt_trans (Nat.add_lt_add_left lt 240) (by decide))

end JsProof.Test262.UriWrite

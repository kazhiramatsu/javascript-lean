import Test262UriOctetsIndex

/-!
The script computes the low surrogate first but supplies the high surrogate first to String.fromCharCode. Subtraction, sign-preserving right shift, AND masks and additions all use the shared primitive evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriOctets
open JsProof.Values JsProof.Objects
open JsProof.Test262.Compound.ArithmeticNumber (run)
open JsProof.Objects.Compound (Binary)
open UriBits (extract mask Extract)
open UriCodec (Mode escape Decodes)
open UriSurrogates (Make make_one make_two decoder)
open UriLiteral (Call)
open NumericSpaces (Steps)

def lowUnit (cp : Nat) := (cp-65536) % 1024 + 0xDC00
def highUnit (cp : Nat) := (cp-65536) / 1024 + 0xD800
def lowExpr (v : Val) :=
  op .add (op .band (op .sub v (num 65536)) (num 0x03FF)) (num 0xDC00)
def highExpr (v : Val) :=
  op .add (op .band (op .shr (op .sub v (num 65536)) (num 10)) (num 0x03FF)) (num 0xD800)

theorem low_ten (x : Exact v n) (small : n < 2^31) :
    Exact (op .band v (num 0x03FF)) (n%1024) := by
  have part := UriBits.extracted (off:=0) (width:=10) small (by decide)
  rw [UriBits.low_extract] at part
  exact x.low part

theorem plus_limit (hi : n < 1024) (endAt : x ≤ 0xDC00) : n+x < 65536 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hi endAt) (by decide)

theorem remainder (lo : 65536 ≤ cp) (hi : cp < 0x110000) : cp-65536 < 1048576 := by
  have sum : 65536 + (cp-65536) < 65536 + 1048576 := by rw [Nat.add_sub_of_le lo];exact hi
  exact Nat.lt_of_add_lt_add_left sum

structure SurrogatePair (v : Val) (cp : Nat) : Prop where
  lo : Exact (lowExpr v) (lowUnit cp)
  hi : Exact (highExpr v) (highUnit cp)
  order : Text.encode cp = [highUnit cp,lowUnit cp]
  make : Make [highUnit cp,lowUnit cp]

theorem pair (exact : Exact v cp) (lo : 65536 ≤ cp) (hi : cp < 0x110000) :
    SurrogatePair v cp := by
  have sub := exact.subtract (Exact.literal (by decide : 65536 ≤ 2^53)) lo
  have enough : cp-65536 < 2^31 := Nat.lt_trans (remainder lo hi) (by decide)
  have q : (cp-65536)/1024 < 1024 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 1024)).mpr (remainder lo hi)
  have l := low_ten sub enough
  have h := low_ten (sub.shift enough (by decide : 10 < 32)) (Nat.lt_trans q (by decide))
  rw [Nat.mod_eq_of_lt q] at h
  have low := plus_limit (Nat.mod_lt (cp-65536) (by decide : 0 < 1024)) (Nat.le_refl 0xDC00)
  have high := plus_limit q (by decide : 0xD800 ≤ 0xDC00)
  exact ⟨l.add (.literal (by decide : 0xDC00 ≤ 2^53)) (Nat.le_trans (Nat.le_of_lt low) (by decide)),
    h.add (.literal (by decide : 0xD800 ≤ 2^53)) (Nat.le_trans (Nat.le_of_lt high) (by decide)),
    by rw [Text.encode,ite_eq_right (Nat.not_lt_of_ge lo)];rfl,make_two high low⟩

end JsProof.Test262.UriOctets

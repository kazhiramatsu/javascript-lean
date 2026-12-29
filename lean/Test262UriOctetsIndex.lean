import Test262UriOctetsPrefix

/-!
Unroll the left-associative source expressions. Every multiplication and addition uses the Number evaluator and each low mask checks all 32 bits.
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

def band (x mask : Nat) := op .band (num x) (num mask)

theorem peel (width : Nat) (bit : width ≤ 31) (aligned : base = 2^width*k)
    (lo : base ≤ x) (hi : x < base+2^width) (small : x < 256) :
    Exact (band x (UriBits.lowMask width)) (x-base) := by
  have mask := UriBits.extracted (n:=x) (off:=0) (width:=width)
    (Nat.lt_trans small (by decide)) (by rw [Nat.zero_add];exact bit)
  rw [UriBits.payload width aligned lo hi,UriBits.mask,Nat.pow_zero,Nat.mul_one] at mask
  exact (Exact.literal (Nat.le_trans (Nat.le_of_lt small) (by decide))).low mask

theorem byte (ok : cont a) : Exact (band a 0x3F) (a-128) :=
  peel 6 (k:=2) (by decide) rfl ok.1 ok.2 (Nat.lt_trans ok.2 (by decide))

theorem cut2 (ok : Live .two a b) : Exact (band a 0x1F) (a-192) :=
  peel 5 (k:=6) (by decide) rfl (Nat.le_trans (by decide : 192 ≤ 194) ok.lo) ok.hi
    (Nat.lt_trans ok.hi (by decide))

theorem cut3 (ok : Live .three a b) : Exact (band a 0x0F) (a-224) :=
  peel 4 (k:=14) (by decide) rfl ok.lo ok.hi (Nat.lt_trans ok.hi (by decide))

theorem cut4 (lo : 240 ≤ a) (hi : a < 245) : Exact (band a 0x07) (a-240) :=
  peel 3 (k:=30) (by decide) rfl lo (Nat.lt_trans hi (by decide)) (Nat.lt_trans hi (by decide))

def index2 (a b : Nat) := op .add (op .mul (band a 0x1F) (num 0x40)) (band b 0x3F)
def index3 (a b c : Nat) := op .add
  (op .add (op .mul (band a 0x0F) (num (64*64))) (op .mul (band b 0x3F) (num 0x40))) (band c 0x3F)
def index4 (a b c d : Nat) := op .add
  (op .add (op .add (op .mul (band a 0x07) (num (64*(64*64)))) (op .mul (band b 0x3F) (num (64*64))))
    (op .mul (band c 0x3F) (num 0x40))) (band d 0x3F)

theorem left {x y z : Nat} (bound : x+y ≤ z) : x ≤ z := Nat.le_trans (Nat.le_add_right ..) bound
theorem right {x y z : Nat} (bound : x+y ≤ z) : y ≤ z := Nat.le_trans (Nat.le_add_left ..) bound

theorem indexed2 (ok : Live .two a b) : Exact (index2 a b) (head .two a b) := by
  have bound : (a-192)*64+(b-128) ≤ 2^53 :=
    Nat.le_trans (Nat.le_of_lt ok.bound.2) (by decide)
  exact ((cut2 ok).multiply (.literal (by decide : 64 ≤ 2^53)) (left bound)).add
    (byte ok.next) bound

theorem expand3 (x y z r : Nat) : (x*r+y)*r+z = x*(r*r)+y*r+z := by
  rw [Nat.add_mul,Nat.mul_assoc]

theorem expand4 (x y z w r : Nat) :
    ((x*r+y)*r+z)*r+w = x*(r*(r*r))+y*(r*r)+z*r+w := by
  simp only [Nat.add_mul,Nat.mul_assoc]

theorem formula3 (a b c : Nat) : extend (head .three a b) c =
    (a-224)*(64*64)+(b-128)*64+(c-128) := by
  exact expand3 (a-224) (b-128) (c-128) 64

theorem formula4 (a b c d : Nat) : extend (extend (head .four a b) c) d =
    (a-240)*(64*(64*64))+(b-128)*(64*64)+(c-128)*64+(d-128) := by
  exact expand4 (a-240) (b-128) (c-128) (d-128) 64

theorem indexed3 (ok : Live .three a b) (next : cont c) :
    Exact (index3 a b c) (extend (head .three a b) c) := by
  have bound := Nat.le_trans (Nat.le_of_lt (range3 ok next).2) (by decide : 65536 ≤ 2^53)
  rw [formula3] at bound ⊢
  have hi := (cut3 ok).multiply (.literal (by decide : 64*64 ≤ 2^53)) (left (left bound))
  have mid := (byte ok.next).multiply (.literal (by decide : 64 ≤ 2^53)) (right (left bound))
  have first := hi.add mid (left bound)
  have result := first.add (byte next) bound
  exact result

theorem indexed4 (lo : 240 ≤ a) (hi : a < 245) (second : cont b) (third : cont c) (last : cont d)
    (valid : extend (extend (head .four a b) c) d < 0x110000) :
    Exact (index4 a b c d) (extend (extend (head .four a b) c) d) := by
  have bound := Nat.le_trans (Nat.le_of_lt valid) (by decide : 0x110000 ≤ 2^53)
  rw [formula4] at bound ⊢
  have hi := (cut4 lo hi).multiply (.literal (by decide : 64*(64*64) ≤ 2^53)) (left (left (left bound)))
  have mid := (byte second).multiply (.literal (by decide : 64*64 ≤ 2^53)) (right (left (left bound)))
  have low := (byte third).multiply (.literal (by decide : 64 ≤ 2^53)) (right (left bound))
  have first := hi.add mid (left (left bound))
  have second := first.add low (left bound)
  have result := second.add (byte last) bound
  exact result

end JsProof.Test262.UriOctets

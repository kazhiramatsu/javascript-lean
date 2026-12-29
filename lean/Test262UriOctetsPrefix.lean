import Test262UriOctetsValue
import Test262UriAscii
import Test262Reflexivity

/-!
The dispatch observes at most 30×64 first-byte pairs, independent of the remaining bytes. Prove safety for all remaining octets by arithmetic bounds.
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

inductive Width where
  | two | three | four
  deriving Repr,DecidableEq,Lean.ToExpr

namespace Width
def first : Width → Nat | .two => 194 | .three => 224 | .four => 240
def size : Width → Nat | .two => 30 | .three => 16 | .four => 5
def stop (w : Width) := w.first+w.size
def base : Width → Nat | .two => 192 | .three => 224 | .four => 240
def suffix : Width → Nat | .two => 1 | .three => 64 | .four => 4096
def start : Width → Nat | .two => 128 | .three => 32 | .four => 32
def limit : Width → Nat | .two => 2048 | .three => 1024 | .four => 272
end Width

def cont (b : Nat) := 128 ≤ b ∧ b < 192
def head (k : Width) (a b : Nat) := (a-k.base)*64 + (b-128)
def extend (acc c : Nat) := acc*64 + (c-128)

/-- These are the source's two early continues, in statement order.
The four-byte client skips F0 90..9F too, although those bytes are valid. -/
def skip : Width → Nat → Nat → Bool
  | .two,_,_ => false
  | .three,a,b => (a == 0xE0 && decide (b ≤ 0x9F)) || (a == 0xED && decide (0xA0 ≤ b))
  | .four,a,b => (a == 0xF0 && decide (b ≤ 0x9F)) || (a == 0xF4 && decide (b ≥ 0x90))

structure Live (k : Width) (a b : Nat) : Prop where
  lo : k.first ≤ a
  hi : a < k.stop
  next : cont b
  used : skip k a b = false

def inside (k : Width) (x : Nat) :=
  decide (k.start ≤ x) && decide (x < k.limit) &&
  (decide (k ≠ .three) || decide (x < 864) || decide (896 ≤ x))

def good (k : Width) :=
  NumericSpaces.checks (fun a =>
    NumericSpaces.checks (fun b => skip k a b || inside k (head k a b)) 128 64)
    k.first k.size

theorem good_two : good .two = true := by kernel_rfl
theorem good_three : good .three = true := by kernel_rfl
theorem good_four : good .four = true := by kernel_rfl

theorem Live.check (ok : Live k a b) : inside k (head k a b) = true := by
  have all : good k = true := by
    cases k
    · exact good_two
    · exact good_three
    · exact good_four
  have row := (NumericSpaces.checks_iff ..).mp all _ ok.lo ok.hi
  have cell := (NumericSpaces.checks_iff ..).mp row _ ok.next.1 ok.next.2
  change skip k a b || inside k (head k a b) = true at cell
  rwa [ok.used,Bool.false_or] at cell

theorem Live.bound (ok : Live k a b) :
    k.start ≤ head k a b ∧ head k a b < k.limit := by
  have h := ok.check
  rw [inside,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  exact h.1

theorem outside (ok : Live .three a b) : head .three a b < 864 ∨ 896 ≤ head .three a b := by
  have h := ok.check
  rw [inside,Bool.and_eq_true,show decide (Width.three ≠ .three) = false from rfl,
      Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  exact h.2

theorem limited (ok : cont c) : c-128 < 64 := by
  have aux : 128 + (c-128) < 128 + 64 := by rw [Nat.add_sub_of_le ok.1];exact ok.2
  exact Nat.lt_of_add_lt_add_left aux

theorem below (hi : p < q) (ok : cont c) : extend p c < q*64 := by
  have le := Nat.mul_le_mul_right 64 (show p+1 ≤ q from hi)
  rw [Nat.succ_mul] at le
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (limited ok) _) le

theorem atLeast (lo : p ≤ q) : p*64 ≤ extend q c :=
  Nat.le_trans (Nat.mul_le_mul_right 64 lo) (Nat.le_add_right ..)

theorem range3 (ok : Live .three a b) (last : cont c) :
    UriCodec.Valid ⟨2,a-224,2048⟩ (extend (head .three a b) c) ∧
    extend (head .three a b) c < 65536 := by
  have lo : 32 ≤ head .three a b := ok.bound.1
  have hi : head .three a b < 1024 := ok.bound.2
  have small := below hi last
  refine ⟨⟨atLeast lo,Nat.lt_trans small (by decide),?_⟩,small⟩
  cases outside ok with
  | inl l => exact Or.inl (below l last)
  | inr r => exact Or.inr (atLeast r)

theorem range4 (ok : Live .four a b) (third : cont c) (last : cont d) :
    0x20000 ≤ extend (extend (head .four a b) c) d ∧
    extend (extend (head .four a b) c) d < 0x110000 := by
  have lo : 32 ≤ head .four a b := ok.bound.1
  have hi : head .four a b < 272 := ok.bound.2
  exact ⟨atLeast (atLeast lo),below (below hi third) last⟩

end JsProof.Test262.UriOctets

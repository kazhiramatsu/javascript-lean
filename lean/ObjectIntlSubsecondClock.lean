import ObjectIntlSubsecondPair
import ObjectIntlSubsecondOptions

/-!
UTC interpretation of the civil constructor inputs. Recover
minute, second and millisecond from each clipped instant. Truncation
is integer division by a positive power of ten, never rounding at a
halfway boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond
open DatePrimitive (millis supported Built)
open Values (Text)
open Options (ascii)

structure Stamp where
  minute : Nat
  second : Nat
  milli : Nat
  deriving Lean.ToExpr, Repr, DecidableEq

def Stamp.civil (x : Stamp) : Dates.Parts :=
  ⟨2019,7,10,1,.ofNat x.minute,.ofNat x.second,.ofNat x.milli⟩
def Stamp.instant (x : Stamp) := millis x.civil
def Stamp.valid (x : Stamp) :=
  decide (x.minute < 60 ∧ x.second < 60 ∧ x.milli < 1000) && supported x.civil &&
  decide (x.instant / 60000 % 60 = Int.ofNat x.minute ∧
    x.instant / 1000 % 60 = Int.ofNat x.second ∧ x.instant % 1000 = Int.ofNat x.milli)

structure Ready (x : Stamp) : Prop where
  clock : x.minute < 60 ∧ x.second < 60 ∧ x.milli < 1000
  date : Built x.civil
  minute : x.instant / 60000 % 60 = Int.ofNat x.minute
  second : x.instant / 1000 % 60 = Int.ofNat x.second
  milli : x.instant % 1000 = Int.ofNat x.milli

theorem ready {x : Stamp} (ok : x.valid = true) : Ready x := by
  rw [Stamp.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,DatePrimitive.built ok.1.2,ok.2.1,ok.2.2.1,ok.2.2.2⟩

def pad (width n : Nat) : Text :=
  let digits := (Nat.toDigits 10 n).map Char.toNat
  List.replicate (width-digits.length) 48 ++ digits

def divisor (n : Nat) := 10^(3-n)
def scaled (x : Stamp) (n : Nat) := x.milli / divisor n
def fraction (x : Stamp) (s : Setting) :=
  s.digits.map fun d => pad d (scaled x d)

theorem truncated (x : Stamp) (n : Nat) :
    scaled x n * divisor n ≤ x.milli ∧ x.milli < (scaled x n+1) * divisor n := by
  have pos : 0 < divisor n := Nat.pow_pos (by decide)
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

theorem scaledAt {x} (ok : Ready x) (n : Nat) :
    scaled x n = (x.instant % 1000).toNat / divisor n := by
  rw [ok.milli];rfl

end JsProof.Objects.Intl.Subsecond

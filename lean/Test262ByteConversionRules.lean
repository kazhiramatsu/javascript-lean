import Test262ByteConversionRead
import Test262Number

/-! Integer wrapping and floating conversion come from the ordinary
DataView codecs. Uint8Clamped first rounds the clamped binary64 value
to the nearest integer, breaking exact ties toward the even neighbor.
The expected table is used only for the SameValue comparison. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ByteConversions
open Values Objects DataViews

def clamp (n : Number) : Nat :=
  match n.finiteUnits with
  | some (true,_) => 0
  | some (false,m) => Binary64.roundEven (min m (255*NumberOps.scale)) NumberOps.scale
  | none => if n.sameValue .posInfinity then 255 else 0

theorem clamp_special :
    clamp .nan = 0 ∧ clamp .negInfinity = 0 ∧ clamp .posInfinity = 255 ∧
    clamp .negZero = 0 ∧ clamp .posZero = 0 := by decide

def number : Datum → Option Number
  | .number n => some n
  | .undef => some .nan
  | _ => none

def input (f : Field) (n : Number) : Objects.Value :=
  .primitive (.number (if f = .clamped then Number.ofNat (clamp n) else n))

def Encoded (f : Format) (x : Objects.Value) (expected : Datum) : Prop :=
  ∃ word variableNaN, f.encode x = some (word,variableNaN) ∧
    f.decode word = .primitive expected

def compare (f : Format) (x : Objects.Value) (expected : Datum) : Bool :=
  match f.encode x with
  | none => false
  | some (word,_) => Properties.same (f.decode word) (.primitive expected)

theorem compare_iff : compare f x expected = true ↔ Encoded f x expected := by
  unfold compare
  cases seen : f.encode x with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,_,eq,_⟩;rw [seen] at eq;cases eq
  | some pair =>
    obtain ⟨word,nan⟩ := pair
    constructor
    · exact fun yes => ⟨word,nan,seen,(Properties.same_iff _ _).mp yes⟩
    · rintro ⟨_,_,eq,actual⟩
      cases Option.some.inj (seen.symm.trans eq)
      exact (Properties.same_iff _ _).mpr actual

def Row (f : Field) (x expected : Datum) : Prop :=
  ∃ n, number x = some n ∧ Encoded f.format (input f n) expected

def row (f : Field) (x expected : Datum) : Bool :=
  match number x with
  | none => false
  | some n => compare f.format (input f n) expected

theorem row_iff : row f x expected = true ↔ Row f x expected := by
  unfold row
  cases seen : number x with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,eq,_⟩;rw [seen] at eq;cases eq
  | some n =>
    constructor
    · exact fun ok => ⟨n,seen,compare_iff.mp ok⟩
    · rintro ⟨_,eq,valid⟩
      cases Option.some.inj (seen.symm.trans eq)
      exact compare_iff.mpr valid

def check (f : Field) : Column → Column → Bool
  | [],[] => true
  | x :: xs,y :: ys => row f x y && check f xs ys
  | _,_ => false

inductive Aligned (f : Field) : Column → Column → Prop where
  | nil : Aligned f [] []
  | cons : Row f x y → Aligned f xs ys → Aligned f (x :: xs) (y :: ys)

theorem check_iff : check f xs ys = true ↔ Aligned f xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil => cases ys with
      | nil => exact fun _ => .nil
      | cons => intro bad;cases bad
    | cons x xs ih =>
      cases ys with
      | nil => intro bad;cases bad
      | cons y ys =>
        rw [check,Bool.and_eq_true]
        exact fun ok => .cons (row_iff.mp ok.1) (ih ok.2)
  · intro ok
    induction ok with
    | nil => rfl
    | cons pair _ ih => rw [check,row_iff.mpr pair,ih];rfl

theorem Aligned.length (ok : Aligned f xs ys) : xs.length = ys.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def atIndex : Column → Nat → Option Datum
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => atIndex xs n

theorem Aligned.each (ok : Aligned f xs ys) (found : atIndex xs i = some x) :
    ∃ y, atIndex ys i = some y ∧ Row f x y := by
  induction ok generalizing i with
  | nil => cases found
  | cons pair _ ih =>
    cases i with
    | zero => cases found;exact ⟨_,rfl,pair⟩
    | succ => exact ih found

end JsProof.Test262.ByteConversions

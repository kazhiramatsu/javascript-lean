import Test262ByteConversionBig
import ObjectBufferInteger

/-! ECMA-262 §§7.1.9, 22.1.2.1–2. ToUint16 reduces the truncated
integer. To form a code point we instead demand an exact integer in
range. A single surrogate is a permissible code point. -/
set_option backward.match.sparseCases false

set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace JsProof.Test262.StringCodes
open Values Objects.DataViews

inductive Method where
  | units | points
  deriving Repr, DecidableEq, Lean.ToExpr

def unit (x : Number) : Nat := residue 2 (integral x)

theorem unit_bound (x : Number) : unit x < 65536 :=
  residue_bound 2 (integral x)

theorem unit_mod (x : Number) : (unit x : Int) = integral x % 65536 :=
  residue_nat 2 (integral x)

theorem unit_exact {n : Int} (small : n.natAbs ≤ 2^53) :
    (unit (.ofInt n) : Int) = n % 65536 := by
  rw [unit_mod,integral_exact small]

theorem unit_special : unit .nan = 0 ∧ unit .posInfinity = 0 ∧
    unit .negInfinity = 0 ∧ unit .posZero = 0 ∧ unit .negZero = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def point (x : Number) : Option Nat :=
  match ByteConversions.integer (.number x) with
  | some (.ofNat n) => if n < 0x110000 then some n else none
  | _ => none

theorem point_iff : point x = some n ↔
    NumberOps.Exact (.number x) (.ofNat n) ∧ n < 0x110000 := by
  rw [← ByteConversions.integer_iff]
  constructor
  · unfold point
    cases e : ByteConversions.integer (.number x) with
    | none => intro ok; cases ok
    | some z =>
      cases z with
      | negSucc _ => intro ok; cases ok
      | ofNat k =>
        dsimp only
        split
        next small => intro ok; cases ok; exact ⟨rfl,small⟩
        next => intro ok; cases ok
  · rintro ⟨exactN,small⟩
    rw [point, exactN]
    exact ite_eq_left small

def fragment (m : Method) (x : Number) : Option Text :=
  match m with
  | .units => some [unit x]
  | .points => (point x).map Text.encode

inductive Fragment (x : Number) : Method → Text → Prop where
  | one {u : Nat} (eq : (u : Int) = integral x % 65536) : Fragment x .units [u]
  | encoded (exactPoint : NumberOps.Exact (.number x) (.ofNat n))
      (limit : n < 0x110000) : Fragment x .points (Text.encode n)

theorem fragment_iff : fragment m x = some s ↔ Fragment x m s := by
  constructor
  · cases m with
    | units => intro eq; cases eq; exact .one (unit_mod _)
    | points =>
      intro ok
      unfold fragment at ok
      cases e : point x with
      | none => rw [e] at ok; cases ok
      | some n =>
        rw [e] at ok
        cases ok
        exact .encoded (point_iff.mp e).1 (point_iff.mp e).2
  · intro h
    cases h with
    | one eq =>
      rw [← unit_mod] at eq
      rw [Int.ofNat_inj.mp eq]
      rfl
    | encoded exactPoint limit =>
      simp only [fragment,point_iff.mpr ⟨exactPoint,limit⟩,Option.map]

theorem fragment_valid (h : Fragment x m s) : Text.Valid s := by
  cases h with
  | one eq =>
    rw [← unit_mod] at eq
    rw [Int.ofNat_inj.mp eq]
    exact Text.valid_singleton.mpr (unit_bound _)
  | encoded _ limit => exact Text.encode_valid limit

theorem rejected_iff : fragment m x = none ↔
    m = .points ∧ ¬ ∃ n, NumberOps.Exact (.number x) (.ofNat n) ∧ n < 0x110000 := by
  constructor
  · cases m with
    | units => intro eq; cases eq
    | points =>
      intro eq
      refine ⟨rfl,?_⟩
      rintro ⟨n,exactPoint,limit⟩
      have ok := fragment_iff.mpr (Fragment.encoded exactPoint limit)
      rw [eq] at ok
      cases ok
  · rintro ⟨rfl,bad⟩
    cases e : point x with
    | none => rw [fragment, e]; rfl
    | some n => exact False.elim (bad ⟨n, point_iff.mp e⟩)

end JsProof.Test262.StringCodes

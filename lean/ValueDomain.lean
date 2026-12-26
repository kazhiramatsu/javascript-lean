import NumberValue
import TextValue
import ValueInput

/- The concrete domain contains arbitrary BigInts, all Number values and
   arbitrary lists of UTF-16 code units. Only representable strings can be
   arguments. No finite list of sample values defines the input domain. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

inductive Datum where
  | undef | null | flag (b : Bool) | big (z : Int)
  | number (n : Number) | text (s : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Datum.WellFormed : Datum → Prop
  | .text s => Text.Representable s
  | _ => True

def Datum.wellFormed : Datum → Bool
  | .text s => s.all (fun u => decide (u < 65536)) && decide (s.length ≤ 9007199254740991)
  | _ => true

-- Prove this directly so list quantification needs no function extensionality.
theorem checked_all {A : Type} (p : A → Bool) (xs : List A) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | cons a as ih =>
    rw [List.all_cons, Bool.and_eq_true, ih]
    constructor
    · intro h x hx
      rcases List.mem_cons.mp hx with rfl|tail
      · exact h.1
      · exact h.2 _ tail
    · intro h
      exact ⟨h _ (.head _), fun x hx => h x (.tail _ hx)⟩

theorem Datum.wellFormed_iff (x : Datum) : x.wellFormed = true ↔ x.WellFormed := by
  cases x with
  | text s =>
    rw [wellFormed, WellFormed, Bool.and_eq_true, checked_all, decide_eq_true_eq]
    exact ⟨fun h => ⟨fun u m => of_decide_eq_true (h.1 u m), h.2⟩,
      fun h => ⟨fun u m => decide_eq_true (h.1 u m), h.2⟩⟩
  | _ => exact ⟨fun _ => trivial, fun _ => rfl⟩

def Literal.value : Literal → Datum
  | .undef => .undef
  | .null => .null
  | .flag b => .flag b
  | .big z => .big z
  | .number neg n => .number (if neg then (Number.ofNat n).negate else Number.ofNat n)
  | .nan => .number .nan
  | .infinity neg => .number (if neg then Number.negInfinity else Number.posInfinity)
  | .text units => .text units

def Datum.truth : Datum → Bool
  | .null | .undef => false
  | .flag b => b
  | .big z => decide (z ≠ 0)
  | .number n => n.truth
  | .text s => Text.truth s

def Datum.nullish : Datum → Bool
  | .null | .undef => true
  | _ => false

def Datum.out (v : Datum) := Output.ret v v.truth v.nullish

def Datum.test (x : Datum) : Test → Bool
  | .isNull => decide (x = .null)
  | .isUndefined => decide (x = .undef)
  | .isNullish => x.nullish
  | .isZero => match x with
    | .number n => n.strictEqual Number.posZero
    | _ => false
  | .isNegZero => match x with
    | .number n => n.sameValue Number.negZero
    | _ => false
  | .isPosZero => match x with
    | .number n => n.sameValue Number.posZero
    | _ => false
  | .isNaN => match x with
    | .number n => n.isNaN
    | _ => false
  | .isFinite => match x with
    | .number n => n.isFinite
    | _ => false

-- The analysis needs only the facts that can affect a branch. A string
-- can have any representable length. Eight means "at least eight".
inductive Shape where
  | undef | null | flag (b : Bool) | big (nonzero : Bool)
  | nan | zero (negative : Bool) | num (finite : Bool) | text (width : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def width (n : Nat) := min n 8

def Number.shape (n : Number) : Shape :=
  if n.isNaN then .nan else
  if n.isZero then .zero (n.sameValue Number.negZero) else .num n.isFinite

def Datum.shape : Datum → Shape
  | .undef => .undef
  | .null => .null
  | .flag b => .flag b
  | .big z => .big (decide (z ≠ 0))
  | .number n => n.shape
  | .text s => .text (width s.length)

def Shape.truth : Shape → Bool
  | .flag b | .big b => b
  | .num _ => true
  | .text n => decide (0 < n)
  | _ => false

def Shape.nullish : Shape → Bool
  | .undef | .null => true
  | _ => false

def Shape.test (s : Shape) : Test → Bool
  | .isNull => decide (s = .null)
  | .isUndefined => decide (s = .undef)
  | .isNullish => s.nullish
  | .isZero => match s with
    | .zero _ => true
    | _ => false
  | .isNegZero => decide (s = .zero true)
  | .isPosZero => decide (s = .zero false)
  | .isNaN => decide (s = .nan)
  | .isFinite => match s with
    | .zero _ => true
    | .num f => f
    | _ => false

-- These are the only cases in which tests against zero need inspection.
theorem Number.classify (n : Number) :
    n = .nan ∨ n = posZero ∨ n = negZero ∨
      (n.isNaN = false ∧ n.isZero = false ∧ n.sameValue posZero = false ∧
        n.sameValue negZero = false ∧ n.strictEqual posZero = false) := by
  cases h : n.isNaN with
  | true => exact .inl ((isNaN_iff _).mp h)
  | false =>
    apply Or.inr
    cases z : n.isZero with
    | true =>
      rcases (isZero_iff n).mp z with hp|hn
      · exact .inl hp
      · exact .inr (.inl hn)
    | false =>
      have hp : n.sameValue posZero = false := by
        cases e : n.sameValue posZero with
        | false => rfl
        | true => cases (sameValue_iff _ _).mp e; cases z
      have hn : n.sameValue negZero = false := by
        cases e : n.sameValue negZero with
        | false => rfl
        | true => cases (sameValue_iff _ _).mp e; cases z
      refine .inr (.inr ⟨rfl, rfl, hp, hn, ?_⟩)
      rw [strictEqual, sameValueZero, h, hp, z]
      rfl

theorem width_lt {i : Nat} (hi : i < 8) (n : Nat) : i < width n ↔ i < n :=
  ⟨fun h => Nat.lt_of_lt_of_le h (Nat.min_le_left _ _), fun h => Nat.lt_min.mpr ⟨h, hi⟩⟩

theorem text_truth (s : Text) : Text.truth s = decide (0 < width s.length) := by
  apply Bool.eq_iff_iff.mpr
  rw [Text.truth_length, decide_eq_true_eq, width_lt (by decide : 0 < 8)]

theorem shape_truth (x : Datum) : x.truth = x.shape.truth := by
  cases x with
  | text s => exact text_truth s
  | number n =>
    rcases n.classify with rfl|rfl|rfl|⟨hn,hz,_⟩
    · rfl
    · rfl
    · rfl
    · simp only [Datum.truth, Datum.shape, Number.shape, Number.truth, hn, hz,
        Bool.false_eq_true, ite_false, Shape.truth]
      rfl
  | _ => rfl

theorem shape_nullish (x : Datum) : x.nullish = x.shape.nullish := by
  cases x with
  | number n =>
    rcases n.classify with rfl|rfl|rfl|⟨hn,hz,_⟩
    · rfl
    · rfl
    · rfl
    · simp only [Datum.nullish, Datum.shape, Number.shape, hn, hz,
        Bool.false_eq_true, ite_false, Shape.nullish]
  | _ => rfl

theorem shape_test (x : Datum) (t : Test) : x.test t = x.shape.test t := by
  cases x with
  | number n =>
    rcases n.classify with rfl|rfl|rfl|⟨hn,hz,hp,hm,hs⟩
    · cases t <;> rfl
    · cases t <;> rfl
    · cases t <;> rfl
    · simp only [Datum.shape, Number.shape, hn, hz, Bool.false_eq_true, ite_false]
      cases t <;> first | rfl | exact hn | exact hp | exact hm | exact hs
  | _ => cases t <;> rfl

private def widths : Nat → List Shape
  | 0 => [.text 0]
  | n+1 => widths n ++ [.text (n+1)]

private theorem width_mem {n i : Nat} (h : i ≤ n) : Shape.text i ∈ widths n := by
  induction n with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    exact .head _
  | succ n ih =>
    rw [widths]
    rcases Nat.lt_or_eq_of_le h with he|he
    · exact List.mem_append_left _ (ih (Nat.le_of_lt_succ he))
    · cases he
      exact List.mem_append_right _ (.head _)

def shapes : List Shape :=
  [.undef, .null, .flag false, .flag true, .big false, .big true, .nan,
   .zero false, .zero true, .num false, .num true] ++ widths 8

theorem covers (x : Datum) : x.shape ∈ shapes := by
  cases x with
  | text s =>
    exact List.mem_append_right _ (width_mem (Nat.min_le_right _ _))
  | flag b =>
    apply List.mem_append_left
    cases b <;> simp only [Datum.shape, List.mem_cons, true_or, or_true]
  | big z =>
    apply List.mem_append_left
    rw [Datum.shape]
    cases decide (z ≠ 0) <;> simp only [List.mem_cons, true_or, or_true]
  | number n =>
    apply List.mem_append_left
    rw [Datum.shape]
    rcases n.classify with rfl|rfl|rfl|⟨hn,hz,_⟩
    · change Shape.nan ∈ _
      simp only [List.mem_cons, true_or, or_true]
    · change Shape.zero false ∈ _
      simp only [List.mem_cons, true_or, or_true]
    · change Shape.zero true ∈ _
      simp only [List.mem_cons, true_or, or_true]
    · simp only [Number.shape, hn, hz, Bool.false_eq_true, ite_false]
      cases n.isFinite <;> simp only [List.mem_cons, true_or, or_true]
  | _ => apply List.mem_append_left; simp only [Datum.shape, List.mem_cons, true_or, or_true]

end JsProof.Values

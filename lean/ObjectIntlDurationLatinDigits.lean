import ObjectIntlDurationAgreement
import ObjectIntlRoundCompose
import ObjectIntlGroupDigits

/-!
Derive a lower NumberFormat partition for native duration operations. Amounts are exact billionths. Reuse the fixed-point and digit-grouping theorems for clock units and for integral short days.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Latin
open Values (Text)
open Options (ascii)
open Sign (part)

structure Data where
  decimal : Text
  group : Text
  minus : Text
  gap : Text
  one : Text
  many : Text
  pair : ListParts.Template

def english : Data :=
  ⟨[46],[44],[45],[32],ascii "day",ascii "days",{between:=[44,32]}⟩

def input (n : NumberCall) : Round.Decimal :=
  ⟨n.negativeZero || decide (n.amount < 0),n.amount.natAbs,9⟩

def limits (n : NumberCall) : Digits.Limits :=
  match n.precision with
  | none => .decimal
  | some (low,high) => ⟨low,high⟩

def direction (n : NumberCall) : Round.Mode :=
  if n.precision.isSome then .trunc else .halfExpand

def width (n : NumberCall) := if n.twoDigits then 2 else 1
def group (n : NumberCall) : GroupDigits.Mode := if n.withGrouping then .auto else .never

def raw (n : NumberCall) := Round.fixedAt (direction n) (input n) (limits n) 1
def digits (n : NumberCall) := (raw n).layout (width n) false

def valid (n : NumberCall) :=
  let f := limits n
  let widthOk := decide (f.low ≤ f.high ∧ f.high ≤ 9)
  let kind := if n.withGrouping then decide (n.style = .short ∧ n.unit = ascii "day" ∧ n.precision = none)
    else true
  let whole := n.precision.isSome && !n.withGrouping || decide (n.amount % billion = 0)
  kind && whole && widthOk && (digits n).wellFormed

def sign (d : Data) (n : NumberCall) :=
  if !n.hideSign && (input n).negative then [part "minusSign" d.minus] else []

def suffix (d : Data) (n : NumberCall) :=
  if n.withGrouping then
    [part "literal" d.gap,part "unit" (if n.amount.natAbs = 1000000000 then d.one else d.many)]
  else []

def unsigned (d : Data) (n : NumberCall) :=
  GroupDigits.numeral (group n) 3 d.group d.decimal (digits n)

def format (d : Data) (n : NumberCall) := sign d n ++ unsigned d n ++ suffix d n

def parts (d : Data) (n : NumberCall) : List NumberPart :=
  (format d n).map (fun part => ⟨part.1,part.2⟩)

theorem groups_ne (n : NumberCall) :
    GroupDigits.groups (group n) 3 (digits n).whole ≠ [] := by
  unfold GroupDigits.groups
  split
  · generalize (digits n).whole = xs
    cases xs.length with
    | zero => intro bad;cases bad
    | succ k =>
      rw [GroupDigits.split]
      split
      · intro bad;cases bad
      · intro bad
        have last := (List.append_eq_nil_iff.mp bad).2
        cases last
  · intro bad;cases bad

theorem nonempty (d : Data) (n : NumberCall) : parts d n ≠ [] := by
  intro bad
  have all := List.map_eq_nil_iff.mp bad
  have none := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp all).1).2
  have empty := (List.append_eq_nil_iff.mp none).1
  cases h : GroupDigits.groups (group n) 3 (digits n).whole with
  | nil => exact groups_ne _ h
  | cons x xs => rw [h] at empty;cases xs <;> cases empty

structure Correct (n : NumberCall) : Prop where
  standalone : n.withGrouping = true → n.style = .short ∧ n.unit = ascii "day" ∧ n.precision = none
  whole : n.withGrouping = true ∨ n.precision = none → n.amount % billion = 0
  bounds : (limits n).low ≤ (limits n).high ∧ (limits n).high ≤ 9
  rounded : Round.Fixed (direction n) (input n) (limits n) 1 (raw n)
  decimal : (digits n).WellFormed
  grouping : (GroupDigits.groups (group n) 3 (digits n).whole).flatten = (digits n).whole

theorem correct {n} (ok : valid n = true) : Correct n := by
  rw [valid] at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨admitted,integer⟩,bounds⟩,body⟩ := ok
  refine ⟨?_,?_,of_decide_eq_true bounds,Round.fixedDone _ _ _ (Nat.succ_pos _),
    Round.Body.sound body,GroupDigits.digitOrder (by decide) ..⟩
  · intro yes
    rw [ite_eq_left yes] at admitted
    exact of_decide_eq_true admitted
  · rintro (yes|no)
    · rw [yes] at integer
      exact of_decide_eq_true (by rw [Bool.not_true,Bool.and_false,Bool.false_or] at integer;exact integer)
    · rw [no] at integer
      exact of_decide_eq_true integer

end Latin

end JsProof.Objects.Intl.Duration.Render

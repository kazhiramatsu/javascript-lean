import ObjectIntlLocaleKind
import NumberOrder

/-!
ECMA-402 (2026) §§9.2.11–14, 11, 13, 16 and 18.
Calendar and numberingSystem use the Unicode type grammar.
Style options are case-sensitive and do not trim input. Numeric
bounds compare the converted binary64 before taking the floor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Constraint
open Values (Text Number)
open Options (field Getter)

inductive Column where
  | calendar | dateDigits | dateStyle | timeStyle | dayPeriod | zoneName
  | dateNumbers | durationNumbers | relativeNumbers | numbers
  | durationDigits | trailing | roundingMode
  deriving Repr, Lean.ToExpr, DecidableEq

def Column.service : Column → Service
  | .durationNumbers | .durationDigits => .duration
  | .relativeNumbers => .relative
  | .numbers | .trailing | .roundingMode => .number
  | _ => .dateTime

def Column.name : Column → String
  | .calendar => "calendar"
  | .dateStyle => "dateStyle"
  | .timeStyle => "timeStyle"
  | .dayPeriod => "dayPeriod"
  | .dateDigits => "fractionalSecondDigits"
  | .zoneName => "timeZoneName"
  | .durationDigits => "fractionalDigits"
  | .trailing => "trailingZeroDisplay"
  | .roundingMode => "roundingMode"
  | _ => "numberingSystem"

def Column.key (c : Column) := field c.name
def Column.option (c : Column) : Getter := ⟨c.key,true,false⟩
def Column.schedule (c : Column) := Options.keys c.service

inductive Rule where
  | keyword (kind : LocaleOptions.Kind)
  | oneOf (choices : List String)
  | between (low high : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def Column.rule : Column → Rule
  | .calendar => .keyword .calendar
  | .dateNumbers | .durationNumbers | .relativeNumbers | .numbers => .keyword .numbering
  | .dateStyle | .timeStyle => .oneOf ["full","long","medium","short"]
  | .dayPeriod => .oneOf ["narrow","short","long"]
  | .zoneName => .oneOf ["short","long","shortOffset","longOffset","shortGeneric","longGeneric"]
  | .dateDigits => .between 1 3
  | .durationDigits => .between 0 9
  | .trailing => .oneOf ["auto","stripIfInteger"]
  | .roundingMode => .oneOf ["ceil","floor","expand","trunc","halfCeil","halfFloor",
      "halfExpand","halfTrunc","halfEven"]

theorem reached (c : Column) : c.option.reached c.service c.schedule = true := by
  cases c <;> rfl

def within (lo hi : Nat) (v : Number) :=
  (Number.ofNat lo).le v && v.le (Number.ofNat hi)

def Bounded (lo hi : Nat) (v : Number) : Prop :=
  let low := Number.ofNat lo
  let high := Number.ofNat hi
  (low ≠ .nan ∧ v ≠ .nan ∧ low.rank ≤ v.rank) ∧ (v ≠ .nan ∧ high ≠ .nan ∧ v.rank ≤ high.rank)

theorem within_iff {lo hi v} : within lo hi v = true ↔ Bounded lo hi v := by
  rw [within,Bool.and_eq_true,Number.le_iff,Number.le_iff]; exact Iff.rfl

def Rule.reject (r : Rule) (s : Text) :=
  match r with
  | .keyword k => !k.admits s
  | .oneOf choices => !LocaleOptions.listed choices s
  | .between .. => false

def Rule.Valid (r : Rule) (s : Text) : Prop :=
  match r with
  | .keyword k => k.Valid s
  | .oneOf choices => ∃ c ∈ choices, Options.ascii c = s
  | .between .. => True

theorem rejected {r : Rule} {s : Text} (bad : r.reject s = true) : ¬r.Valid s := by
  cases r with
  | keyword k => rw [Rule.reject,Bool.not_eq_true'] at bad; exact LocaleOptions.Kind.excludes bad
  | oneOf cs =>
    intro valid
    have yes : LocaleOptions.listed cs s = true := LocaleOptions.listed_iff.mpr valid
    rw [Rule.reject,yes] at bad;cases bad
  | between => cases bad

end JsProof.Objects.Intl.Constraint

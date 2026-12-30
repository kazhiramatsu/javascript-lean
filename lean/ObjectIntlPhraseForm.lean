import ObjectIntlPhraseInput
import ObjectIntlOptions

/-!
English (United States) and Polish (Poland) cardinal rules
specialized to a Number after default decimal rounding. The two sign
policies are kept distinct from tense selection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Phrase
open Values (Text)
open Options (ascii)
inductive Policy where
  | signed | magnitude
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Layout where
  | english | automatic | englishShort | polish | narrow | polishShort
  deriving Repr, Lean.ToExpr, DecidableEq

def Layout.pl (x : Layout) :=
  match x with
  | .polish | .narrow | .polishShort => true
  | _ => false

inductive Form where
  | one | few | many | other
  deriving Repr, Lean.ToExpr, DecidableEq

def cardinal (polish : Bool) (q : Sample) : Form :=
  if q.cents ≠ 0 then .other
  else if q.whole = 1 then .one
  else if !polish then .other
  else if 2 ≤ q.whole % 10 ∧ q.whole % 10 ≤ 4 ∧
    (q.whole % 100 < 12 ∨ 14 < q.whole % 100) then .few
  else .many

inductive UnitId where
  | second | minute | hour | day | week | month | quarter | year
  deriving Repr, Lean.ToExpr, DecidableEq

def UnitId.word : UnitId → Text
  | .second => ascii "second"
  | .minute => ascii "minute"
  | .hour => ascii "hour"
  | .day => ascii "day"
  | .week => ascii "week"
  | .month => ascii "month"
  | .quarter => ascii "quarter"
  | .year => ascii "year"

def units : List UnitId := [.second,.minute,.hour,.day,.week,.month,.quarter,.year]

theorem unitList : units.map UnitId.word = Relative.names := by kernel_rfl

theorem UnitId.strict (u : UnitId) : Relative.singular u.word = some u.word := by
  cases u <;> kernel_rfl

theorem accepted (u : UnitId) (q : Sample) (proto : ObjectId) (h : Heap S) :
    Relative.finish proto h q.number u.word = (.normal ⟨q.number,u.word⟩,h) :=
  normalized q u.strict proto h

/-- String(-0) and String(+0) both use the "0" override key. -/
def special (u : UnitId) (q : Sample) : Option Text :=
  match q with
  | .zero | .minusZero =>
    some (match u with
      | .second => ascii "now"
      | .day => ascii "today"
      | _ => ascii "this " ++ u.word)
  | .minusOne | .one =>
    match u with
    | .hour | .minute | .second => none
    | .day => some (if q.negative then ascii "yesterday" else ascii "tomorrow")
    | _ => some ((if q.negative then ascii "last " else ascii "next ") ++ u.word)
  | _ => none

structure Inflected where
  one : Text
  few : Text
  many : Text
  other : Text
  deriving Repr, Lean.ToExpr

def Inflected.all (s : Text) : Inflected := ⟨s,s,s,s⟩

def Inflected.choose (i : Inflected) : Form → Text
  | .one => i.one
  | .few => i.few
  | .many => i.many
  | .other => i.other

end JsProof.Objects.Intl.Phrase

import ObjectIntlConstraint

/-!
Component rows of CreateDateTimeFormat, ECMA-402 §11.1.2. The style values are distinct option names. Only fractionalSecondDigits uses GetNumberOption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateConflict
open Values (Text Number)
open Options (ascii)
open Constraint (Column Rule)

inductive Field where
  | weekday | era | year | month | day | period | hour | minute | second | digits | zone
  deriving Repr, Lean.ToExpr, DecidableEq
def fields : List Field :=
  [.weekday,.era,.year,.month,.day,.period,.hour,.minute,.second,.digits,.zone]

def Field.name : Field → String
  | .weekday => "weekday"
  | .era => "era"
  | .year => "year"
  | .month => "month"
  | .day => "day"
  | .period => Column.dayPeriod.name
  | .hour => "hour"
  | .minute => "minute"
  | .second => "second"
  | .digits => Column.dateDigits.name
  | .zone => Column.zoneName.name

theorem names : fields.map Field.name = Options.components := rfl

def Field.rule : Field → Rule
  | .weekday | .era | .period => Column.dayPeriod.rule
  | .month => .oneOf ["numeric","2-digit","narrow","short","long"]
  | .year | .day | .hour | .minute | .second => .oneOf ["numeric","2-digit"]
  | .digits => Column.dateDigits.rule
  | .zone => Column.zoneName.rule

inductive Style where
  | date | time
  deriving Repr, Lean.ToExpr, DecidableEq
def styles := [Style.date,.time]
def Style.name : Style → String
  | .date => Column.dateStyle.name
  | .time => Column.timeStyle.name

inductive Input where
  | string (s : Text)
  | number (n : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Row where
  key : Field
  value : Input
  style : Style
  choice : Values.Text
  deriving Repr, Lean.ToExpr

end JsProof.Objects.Intl.DateConflict

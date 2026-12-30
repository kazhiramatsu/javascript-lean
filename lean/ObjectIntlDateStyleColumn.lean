import ObjectIntlDateConflictFields

/-!
A constructor reads each supported key through its ECMA-402 column rule. Style options have direct resolved slots. The other three fields are obtained from a selected pattern.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateStyle
open Values (Text Number)
open DateConflict (Input)

inductive Field where
  | date | time | period | digits | zone
  deriving Lean.ToExpr, Repr, DecidableEq

def Field.column : Field → Constraint.Column
  | .date => .dateStyle
  | .time => .timeStyle
  | .period => .dayPeriod
  | .digits => .dateDigits
  | .zone => .zoneName

def Field.key (k : Field) := k.column.name
def Field.direct : Field → Bool
  | .date | .time => true
  | _ => false

inductive Source where
  | missing
  | text (s : Text)
  | number (n : Number)
  | method (s : Text)
  | fallback (s : Text)
  deriving Lean.ToExpr, Repr, DecidableEq

structure Row where
  arg : Source
  observed : Option Input
  deriving Lean.ToExpr, Repr, DecidableEq

end JsProof.Objects.Intl.DateStyle

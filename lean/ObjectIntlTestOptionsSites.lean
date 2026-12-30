import ObjectIntlTestStringHarness
import ObjectArrayCallbackPlan

/-!
Collator flags and the optional case-first extension, hour-cycle projection
and individual date-time fields. testIntl.js gives a strict subset of
the Section 11 table for timeZoneName. Keep the two lists separate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestOptions
open Values (Text)
open Options (ascii)
open Options.Choice (textValue)
open TestString (Input)

inductive Component where
  | weekday | era | year | month | day | hour | minute | second | zone
  deriving Repr, Lean.ToExpr, DecidableEq

def components : List Component := [.weekday,.era,.year,.month,.day,.hour,.minute,.second,.zone]

def Component.key : Component → String
  | .weekday => "weekday"
  | .era => "era"
  | .year => "year"
  | .month => "month"
  | .day => "day"
  | .hour => "hour"
  | .minute => "minute"
  | .second => "second"
  | .zone => "timeZoneName"

def Component.position : Component → Nat
  | .weekday => 6
  | .era => 7
  | .year => 8
  | .month => 9
  | .day => 10
  | .hour => 12
  | .minute => 13
  | .second => 14
  | .zone => 16

inductive TextKey where
  | caseFirst | field (key : Component)
  deriving Repr, Lean.ToExpr, DecidableEq

def TextKey.first : TextKey → String
  | .caseFirst => "upper"
  | .field .weekday | .field .era => "narrow"
  | .field .zone => "short"
  | .field _ => "2-digit"

def TextKey.others : TextKey → List String
  | .caseFirst => ["lower","false"]
  | .field .weekday | .field .era => ["short","long"]
  | .field .month => ["numeric","narrow","short","long"]
  | .field .zone => ["long"]
  | .field _ => ["numeric"]

def TextKey.tests (k : TextKey) := k.first :: k.others

def TextKey.choices : TextKey → List String
  | .caseFirst => ["upper","lower","false"]
  | .field .weekday | .field .era => ["narrow","short","long"]
  | .field .month => ["numeric","2-digit","narrow","short","long"]
  | .field .zone => ["short","long","shortOffset","longOffset","shortGeneric","longGeneric"]
  | .field _ => ["numeric","2-digit"]

def TextKey.key : TextKey → String
  | .caseFirst => "caseFirst"
  | .field c => c.key

def TextKey.service : TextKey → Service
  | .caseFirst => .collator
  | .field _ => .dateTime

def TextKey.position : TextKey → Nat
  | .caseFirst => 4
  | .field c => c.position

def TextKey.through (k : TextKey) := (Options.names k.service).take k.position ++ [k.key]
def TextKey.later (k : TextKey) := (Options.names k.service).drop (k.position + 1)

theorem partition (k : TextKey) : k.through ++ k.later = Options.names k.service := by
  cases k with
  | caseFirst => rfl
  | field c => cases c <;> rfl

inductive Flag where
  | punctuation | numeric | hour12 (extra : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def Flag.key : Flag → String
  | .punctuation => "ignorePunctuation"
  | .numeric => "numeric"
  | .hour12 _ => "hour12"

def Flag.service : Flag → Service
  | .hour12 _ => .dateTime
  | _ => .collator

def Flag.noReturn : Flag → Bool
  | .hour12 false => true
  | _ => false

def Flag.extras : Flag → Digits.Access.Entries
  | .hour12 true => [("hour",textValue (ascii "numeric")),("minute",textValue (ascii "numeric"))]
  | _ => []

inductive Site where
  | flag (key : Flag) | text (key : TextKey)
  deriving Repr, Lean.ToExpr, DecidableEq

end JsProof.Objects.Intl.TestOptions

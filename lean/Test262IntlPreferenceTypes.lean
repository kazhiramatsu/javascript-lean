import ObjectIntlPreferenceRecord

/-!
Separate parser data from the conversion model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPreference
open Values Objects


inductive Item where
  | no | yes | nil | zero | half | trueText | falseText | hook
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Form where
  | cycle | casing
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.kind : Form → Intl.LocaleOptions.Kind
  | .cycle => .cycle
  | .casing => .casing

def Form.field : Form → Intl.Preference.Field
  | .cycle => .cycle
  | .casing => .casing

def Form.name (f : Form) := f.field.name
open Intl.Preference

def Form.tag : Form → String
  | .cycle => "en-u-hc-"
  | .casing => "en-u-kf-"

inductive Program where
  | choices (f : Form) (items : List Word)
  | booleans (xs : List (Item × Bool))
  | missing (first next : Text) (property : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

end JsProof.Test262.IntlPreference

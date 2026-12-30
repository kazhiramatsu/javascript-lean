import ObjectIntlSignLocale

/-!
A row corresponds to one NumberFormat construction. Currency rows bind
six scalar names. Plain rows destructure the rest into an expected array.
Both method readers require every argument and reference in this order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSign
open Values Objects


open Intl.Sign

inductive Form where
  | decimal | currency | negative | accounting | rounding
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.table : Form → Bool
  | .decimal | .currency => true
  | _ => false

def Form.style : Form → Style
  | .decimal | .negative => .plain
  | .currency | .accounting => .dollars
  | .rounding => .tenths

def Form.modes : Form → List Display
  | .decimal | .currency => [.auto,.always,.never,.exceptZero]
  | .negative | .accounting => [.negative]
  | .rounding => [.exceptZero]

def finite : List Operand := [.finite true .large,.finite true .tiny,.finite true .zero,
  .finite false .zero,.finite false .tiny,.finite false .large]

def Form.arguments (f : Form) : List Operand :=
  match f.style with
  | .dollars => finite
  | .plain => .infinity true :: (finite ++ [.infinity false,.nan])
  | .tenths => [.finite false .hundredth,.finite true .hundredth]

def Form.count (f : Form) := f.modes.length * f.arguments.length

theorem count (f : Form) :
    f.count = match f with
      | .decimal => 36
      | .currency => 24
      | .negative => 9
      | .accounting => 6
      | .rounding => 2 := by cases f <;> rfl

structure Commands (α : Type) where
  site : Site
  form : Form
  expected : List (List α)
  deriving Repr, Lean.ToExpr

abbrev Program := Commands Text
end JsProof.Test262.IntlSign

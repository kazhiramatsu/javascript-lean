import Test262IntlRoundInputLex

/-!
Three precision columns aligned with one string-keyed options matrix. Each
row retains its key, its options and each expected output dictionary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundMatrix
open Values Objects


open IntlDecimalRound (Bag Cases)
open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)

inductive Mode where
  | more | less | auto
  deriving Repr, Lean.ToExpr, DecidableEq

def modes := [Mode.more,.less,.auto]

def Mode.label : Mode → Text
  | .more => ascii "morePrecision"
  | .less => ascii "lessPrecision"
  | .auto => ascii "auto"

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Column := List (Text × Cases)
abbrev Source := List (Text × Bag)
abbrev next := IntlRoundInput.next
def lexAll := IntlLocaleCut.lexAll next

structure Row where
  key : Text
  bag : Bag
  more : Cases
  less : Cases
  auto : Cases
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def Row.atMode (r : Row) : Mode → Cases
  | .more => r.more
  | .less => r.less
  | .auto => r.auto
end JsProof.Test262.IntlRoundMatrix

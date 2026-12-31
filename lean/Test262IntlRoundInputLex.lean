import Test262IntlLocaleCut
import Test262IntlDecimalRoundRead

/-!
Read decimals in object keys as contiguous Number literals. A decimal token
retains its source digits until Number parsing and the shortest-spelling
check. A leading decimal zero disallows legacy octal in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundInput
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Raw := List Char

def decimalToken (c : Char) (cs : Raw) : Option (Runtime.Lex.Part × Raw) := do
  guard (JsProof.digit c)
  let whole := cs.takeWhile JsProof.digit
  guard (c ≠ '0' ∨ whole.isEmpty)
  let '.'::more := cs.dropWhile JsProof.digit | none
  let part := more.takeWhile JsProof.digit
  let rest := more.dropWhile JsProof.digit
  guard (!part.isEmpty && (whole.length+part.length ≤ 14))
  guard (!rest.head?.any JsProof.idStart)
  return (.symbol (.word (String.ofList (c::(whole ++ '.'::part)))),rest)

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '.','.'::'.'::t => some (.symbol (.word "..."),t)
  | _,_ => if JsProof.digit c then decimalToken c cs <|> PromiseMethod.extra line c cs
    else PromiseMethod.extra line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Use where
  | own | number | spread
  deriving DecidableEq, Lean.ToExpr, Repr

structure Group where
  via : Use
  suite : IntlDecimalRound.Suite
  deriving Lean.ToExpr, Repr

structure Program where
  order : List Intl.Round.Alphabet
  groups : List Group
  deriving Lean.ToExpr, Repr

def bag := IntlDecimalRound.Read.bag 14 []
def rows := IntlDecimalRound.Read.rows 66 []

end JsProof.Test262.IntlRoundInput

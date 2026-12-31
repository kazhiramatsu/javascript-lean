import Test262IntlPlainNumberLex
import Test262IntlSignPartsRead
import ObjectIntlNumberSpanTemplate

/-!
Separate two Number literals from the two named string constants.
Each named formatter has one exact options shape. A sent value for
the zip generator is not part of this grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


open Intl.NumberSpan
open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (Reader take)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  if JsProof.digit c then IntlRoundInput.next line c cs else
  if c = '*' then some (.symbol (.word "#star"),cs) else
  IntlSign.Read.token line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Pair where
  | numbers (a b : IntlPlainNumber.Literal)
  | strings (a b : Text)
  deriving Repr, Lean.ToExpr

inductive Want where
  | text (s : Text)
  | parts (xs : List Item)
  deriving Repr, Lean.ToExpr

structure Call where
  form : Plan
  values : Pair
  expected : Want
  deriving Repr, Lean.ToExpr

structure Program where
  site : Site
  calls : List Call
  deriving Repr, Lean.ToExpr

def numbers (ts : Tokens) : Option (Pair × Tokens) := do
  let (x,t) ← IntlPlainNumber.operand false ts
  let (y,t) ← IntlPlainNumber.operand false (← take [.comma] t)
  return (.numbers x y,t)

def localName : Plan → String
  | .whole => "nf"
  | .signed => "nf2"
  | .decimal => "nf3"

def options (l : Site) (p : Plan) : Words :=
  if p = .decimal then [] else
    [.comma,.lc,.word "style",.colon,.str (ascii "currency"),.comma,
      .word "currency",.colon,.str (ascii l.currency),.comma] ++
    (if p = .whole then [.word "maximumFractionDigits",.colon,.number 0]
      else [.word "signDisplay",.colon,.str (ascii "always")]) ++ [.comma,.rc]

def construct (l : Site) (p : Plan) : Words :=
  [.word "const",.word (localName p),.eq,.word "new",.word "Intl",.dot,
    .word "NumberFormat",.lp,.str l.tag] ++ options l p ++ [.rp,.semi]

def first : Reader Site := fun t =>
  match take (construct .us .whole) t with
  | some rest => some (.us,rest)
  | none => (take (construct .portugal .whole) t).map (fun r => (.portugal,r))
end JsProof.Test262.IntlNumberSpan

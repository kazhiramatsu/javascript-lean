import Test262IntlLocaleCut
import Test262IntlNumeralLex

/-!
Keep all three numeric operands. Spread and <= must be contiguous punctuators.
The diagnostic template permits exactly the two variables in scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSystemDigits
open Values


open IntlNumeral.Read (sourceToken template)
open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '.','.'::'.'::t => some (.symbol (.word "..."),t)
  | '<','='::t => some (.symbol (.word "<="),t)
  | _,_ => sourceToken line c cs

def lexAll := IntlLocaleCut.lexAll next

structure Program where
  width : Nat
  start : Nat
  stop : Nat
  deriving Repr, Lean.ToExpr

def number : Reader Nat
  | ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def compare : Words := [.word "assert",.dot,.word "sameValue",.lp]
def loop : Words :=
  [.word "for",.lp,.word "let",.lb,.word "numberingSystem",.comma,.word "digits",.rb,
   .word "of",.word "Object",.dot,.word "entries",.lp,.word "numberingSystemDigits",.rp,.rp,.lc,
   .word "let",.word "digitList",.eq,.lb,.word "...",.word "digits",.rb,.semi]
def create : Words :=
  [.word "let",.word "nf",.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,
   .word "undefined",.comma,.lc,.word "numberingSystem",.rc,.rp,.semi]

def diagnostic := template "numberingSystem: ${numberingSystem}, digit: ${i}"

def parse (ts : Tokens) : Option Program := do
  let t ← take (loop ++ compare ++ [.word "digitList",.dot,.word "length",.comma]) ts
  let (width,t) ← number t
  let t ← take ([.rp,.semi] ++ create ++ [.word "for",.lp,.word "let",.word "i",.eq]) t
  let (start,t) ← number t
  let t ← take [.semi,.word "i",.word "<="] t
  let (stop,t) ← number t
  let [] ← take ([.semi,.increment,.word "i",.rp,.lc] ++ compare ++
    [.word "nf",.dot,.word "format",.lp,.word "i",.rp,.comma,.word "digitList",.lb,.word "i",
     .rb,.comma,diagnostic,.rp,.semi,.rc,.rc]) t | none
  return ⟨width,start,stop⟩

end JsProof.Test262.IntlSystemDigits

import Test262IntlLocaleCut
import Test262PromiseMethodLex

/-!
Closed grammar for a fresh no-flags RegExp or the valueOf loop.
String addition here concatenates literal UTF-16 units.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainSpecial
open Values


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)

abbrev Words := List Lexeme
abbrev Tokens := Runtime.Tokens
def next := PromiseMethod.extra
def lexAll := IntlLocaleCut.lexAll next

structure Table where
  simple : Text
  method : Text
  beginning : Text
  ending : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | regex (source : Text) (messages : List Text)
  | coercion (rows : Table)
  deriving Repr, Lean.ToExpr

def standard : Words := [.word "var",.word "formatter",.eq,.word "new",.word "Intl",.dot,
  .word "NumberFormat",.lp,.rp,.semi]

def assertStart (same : Bool) : Words := [.word "assert",.dot,
  .word (if same then "sameValue" else "notSameValue"),.lp]

def applyCall (v : Words) : Words :=
  [.word "formatter",.dot,.word "format",.lp] ++ v ++ [.rp,.semi]

def concatenate : Nat → Reader Text
  | n+1,⟨.str s,_⟩::⟨.plus,_⟩::t => do
    let (tail,t) ← concatenate n t
    return (s++tail,t)
  | _,⟨.str s,_⟩::t => some (s,t)
  | _,_ => none

def checkMessage (before : Words) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str text,_⟩::t ← take (before++[.comma]) ts | none
  return (text,← take [.rp,.semi] t)
end JsProof.Test262.IntlPlainSpecial

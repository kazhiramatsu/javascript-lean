import Test262IntlCollatorRequestedMatrix
import ObjectIntlSystemChoiceResults

/-!
Use the shared helper, dynamic-key assignments, distinct-list test and
nested override grammar. The let-bound variables have the same lifetimes
within the corresponding callbacks. Require => adjacent on the binder's
line, keep the two receiver bindings distinct and retain both expected
strings even if the host would skip a branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSystemChoice
open Values Objects


open Objects.Intl.SystemChoice
open Objects.Intl.Options (ascii)
open IntlCollatorRequested (resolved startLoop endLoop assertSame compare)
open IntlNumeral.Read (text rows)
open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
def next := PromiseMethod.extra
def lexAll := IntlLocaleCut.lexAll next

structure Guarded where
  guardValue : Text
  suffix : Text
  expected : Text
  deriving Lean.ToExpr, Repr

inductive Program where
  | casing (latin arabic : Guarded)
  | options
  deriving Lean.ToExpr, Repr

def q (s : String) := Lexeme.str (ascii s)
def make : Words := [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp]
def defaultBinding : Words :=
  [.word "let",.word "defaultLocale",.eq,.word "getLocaleBaseName",.lp] ++ make ++ [.rp] ++
  resolved ++ [.dot,.word "locale",.rp,.semi]

def start (ts : Tokens) : Option Tokens := do
  let t ← take (defaultBinding ++
    [.word "let",.word "supportedNumberingSystems",.eq,.lb,q "latn",.comma,q "arab",.rb,
     .dot,.word "filter",.lp,.word "nu"]) ts
  let ⟨.arrow,false⟩::t := t | none
  take (make ++ [.word "defaultLocale",.plus,q "-u-nu-",.plus,.word "nu",.rp] ++
    resolved ++ [.dot,.word "numberingSystem",.same,.word "nu",.rp,.semi]) t

def guarded : Reader Guarded := fun ts => do
  let (k,t) ← text (← take [.word "if",.lp,.word "supportedNumberingSystems",
    .dot,.word "includes",.lp] ts)
  let (extension,t) ← text (← take ([.rp,.rp,.lc,.word "let",.word "numberFormat",.eq] ++
    make ++ [.word "defaultLocale",.plus]) t)
  let (expected,t) ← text (← take ([.rp,.semi] ++ assertSame ++ [.word "numberFormat"] ++ resolved ++
    [.dot,.word "numberingSystem",.comma]) t)
  let (_,t) ← text (← take [.comma] t)
  return (⟨k,extension,expected⟩,← take [.rp,.semi,.rc] t)

def binding : Lexeme → Lexeme
  | .word "Collator" => .word "NumberFormat"
  | .word "collator" => .word "numberFormat"
  | .word "var" => .word "let"
  | x => x

def matrix (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "options",.eq,.lb,.lc,.word "key",.colon,q "nu",.comma,
     .word "property",.colon,q "numberingSystem",.comma,.word "type",.colon,q "string",.comma,
     .word "values",.colon,.word "supportedNumberingSystems",.rc,.comma,.rb,.semi,.word "options"] ts
  let t ← take (startLoop "option" ++
    [.word "let",.word "numberFormat",.comma,.word "opt",.comma,.word "result",.semi,
      .word "let",.word "supportedValues",.eq,.lb,.rb,.semi]) t
  let loop := [.word "supportedValues"] ++ startLoop "value"
  let left := IntlCollatorRequested.discover ++ loop ++ IntlCollatorRequested.call (some "value") false
  let t ← compare (← take (left.map binding) t)
  let right := endLoop ++ loop ++ IntlCollatorRequested.conflicting
  let t ← compare (← take (right.map binding) t)
  let [] ← take ([.rc] ++ endLoop ++ endLoop) t | none
  return .options

def parse (ts : Tokens) : Option Program := do
  let t ← start ts
  if let some (x,t) := guarded t then
    let (y,[]) ← guarded t | none
    return .casing x y
  matrix t

end JsProof.Test262.IntlSystemChoice

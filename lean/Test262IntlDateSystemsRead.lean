import Test262IntlSystemChoiceRun
import ObjectIntlDateSystemsTrials

/-!
Recognize the two filters with distinct parameter names and
the four guarded constructor calls or two dynamic-key object rows.
The three callback bodies reuse the Collator grammar after changing
the constructor, local binding, and declaration kind.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateSystems
open Values (Text Number)
open Objects


open Intl.DateSystems
open Intl.Options (ascii)
open Intl.CollatorRequested (Base)
open Intl.Numeral (Catalog)

open IntlCollatorRequested (resolved startLoop endLoop assertSame compare)
open IntlNumeral.Read (text)
open IntlSystemChoice (Guarded q)
open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
def next := PromiseMethod.extra
def lexAll := IntlLocaleCut.lexAll next

inductive Program
  | casing (latin arabic gregory chinese : Guarded)
  | options
  deriving Lean.ToExpr, Repr

def make : Words := [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp]
def defaultBinding : Words :=
  [.word "let",.word "defaultLocale",.eq,.word "getLocaleBaseName",.lp] ++ make ++ [.rp] ++
  resolved ++ [.dot,.word "locale",.rp,.semi]

def key (ca : Bool) := if ca then "ca" else "nu"
def name (ca : Bool) := if ca then "calendar" else "numberingSystem"
def selected (ca : Bool) := if ca then "supportedCalendars" else "supportedNumberingSystems"

def discovery (ca : Bool) (ts : Tokens) : Option Tokens := do
  let first := if ca then "gregory" else "latn"
  let second := if ca then "chinese" else "arab"
  let t ← take [.word "let",.word (selected ca),.eq,.lb,q first,.comma,q second,.rb,
    .dot,.word "filter",.lp,.word (key ca)] ts
  let ⟨.arrow,false⟩::t := t | none
  take (make ++ [.word "defaultLocale",.plus,q ("-u-" ++ key ca ++ "-"),.plus,.word (key ca),.rp]
    ++ resolved ++ [.dot,.word (name ca),.same,.word (key ca),.rp,.semi]) t

def guarded (ca : Bool) : Reader Guarded := fun ts => do
  let (k,t) ← text (← take [.word "if",.lp,.word (selected ca),.dot,.word "includes",.lp] ts)
  let (extension,t) ← text (← take ([.rp,.rp,.lc,.word "let",.word "dateTimeFormat",.eq] ++
    make ++ [.word "defaultLocale",.plus]) t)
  let (expected,t) ← text (← take ([.rp,.semi] ++ assertSame ++ [.word "dateTimeFormat"] ++
    resolved ++ [.dot,.word (name ca),.comma]) t)
  let label := if ca then "Calendar" else "Numbering system"
  let t ← take [.comma,q (label ++ " option should be in lower case"),.rp,.semi,.rc] t
  return (⟨k,extension,expected⟩,t)

def row (ca : Bool) : Words :=
  [.lc,.word "key",.colon,q (key ca),.comma,.word "property",.colon,q (name ca),.comma,
   .word "type",.colon,q "string",.comma,.word "values",.colon,.word (selected ca),.rc]

def binding : Lexeme → Lexeme
  | .word "Collator" => .word "DateTimeFormat"
  | .word "collator" => .word "dateTimeFormat"
  | .word "var" => .word "let"
  | x => x

def matrix (ts : Tokens) : Option Program := do
  let t ← take ([.word "let",.word "options",.eq,.lb] ++ row false ++ [.comma] ++ row true ++
    [.rb,.semi,.word "options"]) ts
  let t ← take (startLoop "option" ++
    [.word "let",.word "dateTimeFormat",.comma,.word "opt",.comma,.word "result",.semi,
      .word "let",.word "supportedValues",.eq,.lb,.rb,.semi]) t
  let loop := [.word "supportedValues"] ++ startLoop "value"
  let left := IntlCollatorRequested.discover ++ loop ++ IntlCollatorRequested.call (some "value") false
  let t ← compare (← take (left.map binding) t)
  let right := endLoop ++ loop ++ IntlCollatorRequested.conflicting
  let t ← compare (← take (right.map binding) t)
  let [] ← take ([.rc] ++ endLoop ++ endLoop) t | none
  return .options

def parse (ts : Tokens) : Option Program := do
  let t ← discovery false (← take defaultBinding ts)
  if let some (latn,t) := guarded false t then
    let (arab,t) ← guarded false t
    let (greg,t) ← guarded true (← discovery true t)
    let (zh,[]) ← guarded true t | none
    return .casing latn arab greg zh
  matrix (← discovery true t)

end JsProof.Test262.IntlDateSystems

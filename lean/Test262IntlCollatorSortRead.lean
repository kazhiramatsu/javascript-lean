import Test262IntlNumeralLex
import Test262IntlLocaleCut
import ObjectIntlOptions

/-!
Recognize the two distinct callback flows. Keep their Array receivers,
assignment alias, loops, locale list, construction options and helper call.
Never accept a line terminator between return and its operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorSort
open Values Objects


open Intl.Options (ascii)
open IntlNumeral.Read (text rows)
open PromiseMethod (take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '?' then some (.symbol (.word "?"),cs)
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Setting where
  | default | search | primary
  deriving Repr, Lean.ToExpr

abbrev Locale := Option String
def locales : List Locale := [none,some "de",some "de-u-co-phonebk",some "en",some "ja",some "sv"]
def settings : List Setting := [.default,.search,.primary]

abbrev Case := Locale × Setting
def schedule : List Case := locales.flatMap (fun l => settings.map (fun s => (l,s)))

structure Program where
  inputs : List Text
  locale : Bool
  deriving Repr, Lean.ToExpr

def localeLit : Locale → Words
  | none => [.word "undefined"]
  | some s => [.lb,.str (ascii s),.rb]

def optionLit : Setting → Words
  | .default => [.word "undefined"]
  | .search => [.lc,.word "usage",.colon,.str (ascii "search"),.rc]
  | .primary => [.lc,.word "sensitivity",.colon,.str (ascii "base"),.comma,
      .word "ignorePunctuation",.colon,.word "true",.rc]

def declare (name : String) := [Lexeme.word "var",.word name,.eq]
def loop (name : String) := [Lexeme.word name,.dot,.word "forEach",.lp,.word "function",
  .lp,.word name,.rp,.lc]

def matrix : Words :=
  declare "locales" ++ [.lb] ++ ((locales.map localeLit).intersperse [.comma]).flatten ++
  [.rb,.semi] ++ declare "options" ++ [.lb] ++
  ((settings.map optionLit).intersperse [.comma]).flatten ++ [.rb,.semi] ++
  loop "locales" ++ loop "options" ++ [.word "var"]

def fresh (binding : String) : Words :=
  [.word binding,.eq,.word "new",.word "Intl",.dot,.word "Collator",.lp,
    .word "locales",.comma,.word "options",.rp,.semi]

def compare (s : String) := [Lexeme.word s,.dot,.word "compare"]
def copied := declare "referenceSorted" ++ [.word "strings",.dot,.word "slice",.lp,.rp]
def sort : Words := [.dot,.word "sort",.lp]
def callback : Words := [.word "function",.lp,.word "a",.comma,.word "b",.rp,.lc,.word "return"]
def ending : Words := [.rp,.semi,.rc,.rp,.semi]

def first (locale : Bool) : Words :=
  if locale then fresh "referenceCollator" ++ copied ++ sort ++ compare "referenceCollator" ++
    [.rp,.semi,.word "strings"] ++ sort ++ callback
  else fresh "collatorObj" ++ declare "compareFunc" ++ compare "collatorObj" ++ [.semi] ++
    copied ++ [.semi,.word "referenceSorted"] ++ sort ++ callback

def second (locale : Bool) : Words :=
  if locale then [.word "a",.dot,.word "localeCompare",.lp,.word "b",.comma,.word "locales",
    .comma,.word "options"] ++ ending
  else compare "collatorObj" ++ [.lp,.word "a",.comma,.word "b"] ++ ending ++
    declare "sorted" ++ [.word "strings",.semi,.word "sorted"] ++ sort ++
    [.word "compareFunc",.rp,.semi]

def message (locale : Bool) : Words :=
  let json : Words := [.word "JSON",.dot,.word "stringify",.lp,.word "options",.rp]
  let opts : Words := if locale then json else
    [.lp,.word "options",.word "?"] ++ json ++ [.colon,.word "options",.rp]
  [.word "assert",.dot,.word "compareArray",.lp,.word (if locale then "strings" else "sorted"),
   .comma,.word "referenceSorted",.comma,.str (ascii "(Testing with locales "),.plus,.word "locales",
   .plus,.str (ascii "; options "),.plus] ++ opts ++ [.plus,.str (ascii ".)")] ++
  ending ++ [.rc,.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let t ← take (declare "strings" ++ [.lb]) ts
  let (xs,t) ← rows text t.length t
  let t ← take ([.semi] ++ matrix) t
  let locale ← match t with
    | ⟨.word "collatorObj",_⟩::_ => some false
    | ⟨.word "referenceCollator",_⟩::_ => some true
    | _ => none
  let t ← take (first locale) t
  let ⟨_,false⟩::_ := t | none
  let [] ← take (second locale ++ message locale) t | none
  return ⟨xs,locale⟩

end JsProof.Test262.IntlCollatorSort

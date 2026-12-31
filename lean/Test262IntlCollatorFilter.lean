import ObjectIntlCollatorFilterRun
import Test262IntlCollatorDataRead
import Test262Source
import Test262Reflexivity

/-!
Source bridge for the four property-name-driven searches. All input,
expected and target strings come from the source. The predicate compares
the candidate to the target and uses strict equality to Number zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorFilter
open Values Objects


open Intl.CollatorFilter (Level Query)
open Intl.Options (ascii)
open IntlCollatorData (readArray supportedPrefix newCollator sensitivity)
open PromiseMethod (take)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Program := Query
def next := IntlCollatorData.next
def lexAll := IntlLocaleCut.lexAll next

def opening : Words :=
  [.word "var",.word "locales",.eq,.lb] ++ supportedPrefix sensitivity ++
    [.word "var",.word "target",.eq]

def loop : Words :=
  [.rc,.semi,.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "expected",.rp,
   .dot,.word "forEach",.lp,.word "function",.lp,.word "sensitivity",.rp,.lc,
   .word "var",.word "collator",.eq] ++ newCollator ++ [.lb,.word "locale",.rb,.comma,.lc,
   .word "usage",.colon,.str (ascii "search"),.comma,.word "sensitivity",.colon,
   .word "sensitivity",.comma] ++ IntlCollatorData.lookup ++ [.word "var",.word "matches",.eq,.word "input",
   .dot,.word "filter",.lp,.word "function",.lp,.word "v",.rp,.lc,.word "return"]

def close : Words :=
  [.word "collator",.dot,.word "compare",.lp,.word "v",.comma,.word "target",.rp,.same,
   .number 0,.semi,.rc,.rp,.semi] ++ IntlCollatorData.compare ++ [.word "matches",.comma,.word "expected",
   .lb,.word "sensitivity",.rb,.rp,.semi,.rc,.rp,.semi,.rc,.rp,.semi]

def row (k : Level) (ts : Tokens) : Option (List Text × Tokens) := do
  readArray (← take [.str (ascii k.name),.colon] ts)

def parse (ts : Tokens) : Option Program := do
  let (target,t) ← IntlNumeral.Read.text (← take opening ts)
  let (xs,t) ← readArray (← take [.semi,.word "var",.word "input",.eq] t)
  let (b,t) ← row .base (← take [.semi,.word "var",.word "expected",.eq,.lc] t)
  let (a,t) ← row .accent (← take [.comma] t)
  let (c,t) ← row .casing (← take [.comma] t)
  let (v,t) ← row .variant (← take [.comma] t)
  let t ← take loop t
  let ⟨_,false⟩::_ := t | none
  let [] ← take close t | none
  return ⟨target,xs,⟨b,a,c,v⟩⟩

def verify := Intl.CollatorFilter.verify

def Passed (p : Program) :=
  IntlCollatorData.Supported sensitivity ∧ Intl.CollatorFilter.Checked p

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨IntlCollatorData.sensitivitySupported,Intl.CollatorFilter.verified ok⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCollatorFilter

import Test262IntlCollatorDataLocale
import Test262IntlNumeralLex
import Test262IntlLocaleCut

/-!
Read all comparison inputs and both expected arrays from the Script.
The finite weights are selected by the construction site, never by the
candidate order of the supplied expectations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorData
open Values Objects


open Intl.Options (ascii)
open IntlNumeral.Read (text rows)
open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
def next : IntlLocaleCut.Step := PromiseMethod.extra
def lexAll := IntlLocaleCut.lexAll next

structure Trial where
  input : List Text
  expected : List Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | basic (t : Trial)
  | phone (t : Trial)
  | usage (x y : Trial)
  deriving Repr, Lean.ToExpr

def newCollator : Words := [.word "new",.word "Intl",.dot,.word "Collator",.lp]
def compare : Words := [.word "assert",.dot,.word "compareArray",.lp]
def sort : Words := [.dot,.word "sort",.lp]
def lookup : Words := [.word "localeMatcher",.colon,.str (ascii "lookup"),.rc,.rp,.semi]
def tags (xs : List Text) : Words := ((xs.map Lexeme.str).intersperse .comma) ++ [.rb,.semi]

def supportedPrefix (xs : List Text) : Words :=
  tags xs ++ [.word "locales",.eq,.word "Intl",.dot,.word "Collator",.dot,.word "supportedLocalesOf",
    .lp,.word "locales",.comma,.lc] ++ lookup ++ [.word "locales",.dot,.word "forEach",.lp,
    .word "function",.lp,.word "locale",.rp,.lc]

def standard : Words :=
  supportedPrefix basic ++ [.word "var",.word "collator",.eq] ++ newCollator ++
    [.lb,.word "locale",.rb,.comma,.lc,.word "sensitivity",.colon,.str (ascii "variant"),.comma] ++
    lookup

def telephone : Words :=
  tags [first,second] ++ [.word "var",.word "collator",.eq] ++ newCollator ++
    [.word "locales",.comma,.lc] ++ lookup ++ [.word "if",.lp,.word "locales",.dot,.word "indexOf",
      .lp,.word "collator",.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale",.rp,
      .word "!==",.minus,.number 1,.rp,.lc]

def readArray : Reader (List Text) := fun ts => do
  let ts ← take [.lb] ts
  rows text ts.length ts

def single (phone : Bool) (ts : Tokens) : Option Program := do
  let ts ← take (if phone then telephone else standard) ts
  let (xs,t) ← readArray (← take [.word "var",.word "a",.eq] ts)
  let (ys,t) ← readArray (← take ([.semi,.word "a"] ++ sort ++ [.word "collator",.dot,
    .word "compare",.rp,.semi,.word "var",.word "expected",.eq]) t)
  let close : Words := if phone then [] else [.rp,.semi]
  let [] ← take ([.semi] ++ compare ++ [.word "a",.comma,.word "expected",.rp,.semi,.rc] ++ close) t
    | none
  return if phone then .phone ⟨xs,ys⟩ else .basic ⟨xs,ys⟩

def check (s : String) : Reader Trial := fun ts => do
  let (xs,t) ← readArray (← take compare ts)
  let (ys,t) ← readArray (← take (sort ++ newCollator ++ [.str (ascii "de"),.comma,.lc,
    .word "usage",.colon,.str (ascii s),.rc,.rp,.dot,.word "compare",.rp,.comma]) t)
  return (⟨xs,ys⟩,← take [.comma,.str (ascii s),.rp,.semi] t)

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::_) => do
    let t ← take [.word "var",.word "locales",.eq,.lb] ts
    let ⟨.str lang,_⟩::_ := t | none
    single (lang == first) t
  | ts => do
    let (x,t) ← check "sort" ts
    let (y,[]) ← check "search" t | none
    return .usage x y

end JsProof.Test262.IntlCollatorData

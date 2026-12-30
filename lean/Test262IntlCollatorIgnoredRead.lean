import ObjectIntlCollatorIgnoredRecord
import Test262IntlNumeralLex
import Test262IntlLocaleCut

/-!
Read every testArray string and every own-name array of the object
literal. Only the reference sort follows a full slice. Subsequent
sorts mutate the same receiver. Both message serializations are present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorIgnored
open Values Objects


open Intl.CollatorIgnored
open Intl.Options (ascii)
open PromiseMethod (take Reader)
open IntlNumeral.Read (text rows)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := PromiseMethod.extra
def lexAll := IntlLocaleCut.lexAll next

structure Program where
  inputs : List Text
  table : Table
  deriving Repr, Lean.ToExpr

def more : Nat → Reader Table
  | 0,_ => none
  | n+1,ts => do
    let (k,t) ← text ts
    let (xs,t) ← rows text 8 (← take [.colon,.lb] t)
    guard (!xs.isEmpty)
    match t with
    | ⟨.rc,_⟩::t => return ([(k,xs)],t)
    | ⟨.comma,_⟩::t =>
      let (ys,t) ← more n t
      return ((k,xs)::ys,t)
    | _ => none

def beginVar (name : String) : Words := [.word "var",.word name,.eq]
def construct : Words := [.word "new",.word "Intl",.dot,.word "Collator",.lp]
def resolve : Words := [.dot,.word "resolvedOptions",.lp,.rp]
def json (x : String) : Words := [.word "JSON",.dot,.word "stringify",.lp,.word x,.rp]
def sort (target : String) : Words :=
  [.dot,.word "sort",.lp,.word target,.dot,.word "compare",.rp]

def baseline : Words :=
  beginVar "defaultLocale" ++ [.word "getLocaleBaseName",.lp] ++ construct ++ [.rp] ++
    resolve ++ [.dot,.word "locale",.rp,.semi] ++
  beginVar "defaultCollator" ++ construct ++ [.lb,.word "defaultLocale",.rb,.rp,.semi] ++
  beginVar "defaultOptions" ++ [.word "defaultCollator"] ++ resolve ++ [.semi] ++
  beginVar "defaultOptionsJSON" ++ json "defaultOptions" ++ [.semi] ++
  beginVar "defaultSortedArray" ++ [.word "testArray",.dot,.word "slice",.lp,.number 0,.rp] ++
    sort "defaultCollator" ++ [.semi] ++ beginVar "keyValues" ++ [.lc]

def loop (x : String) : Words :=
  [.dot,.word "forEach",.lp,.word "function",.lp,.word x,.rp,.lc]
def dual : Words :=
  [.semi,.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "keyValues",.rp] ++
  loop "key" ++ [.word "keyValues",.lb,.word "key",.rb] ++ loop "value" ++
  beginVar "collator" ++ construct ++ [.lb,.word "defaultLocale",.plus,.str (ascii "-u-"),
    .plus,.word "key",.plus,.str (ascii "-"),.plus,.word "value",.rb,.rp,.semi] ++
  beginVar "options" ++ [.word "collator"] ++ resolve ++ [.semi]

def sameValue (arg : Words) (reference : String) (ts : Tokens) : Option Tokens := do
  let (_,t) ← text (← take ([.word "assert",.dot,.word "sameValue",.lp] ++ arg ++
    [.comma,.word reference,.comma]) ts)
  let (_,t) ← text (← take ([.plus] ++ arg ++ [.plus]) t)
  let (_,t) ← text (← take [.plus,.word "key",.plus] t)
  let (_,t) ← text (← take [.plus,.word "value",.plus] t)
  take [.rp,.semi] t

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← rows text 32 (← take (beginVar "testArray" ++ [.lb]) ts)
  let (kvs,t) ← more 12 (← take ([.semi] ++ baseline) t)
  let t ← sameValue [.word "options",.dot,.word "locale"] "defaultLocale" (← take dual t)
  let t ← sameValue (json "options") "defaultOptionsJSON" t
  let [] ← take ([.word "assert",.dot,.word "compareArray",.lp,.word "testArray"] ++
    sort "collator" ++ [.comma,.word "defaultSortedArray",.rp,.semi,.rc,.rp,.semi,.rc,.rp,.semi]) t
    | none
  return ⟨xs,kvs⟩

end JsProof.Test262.IntlCollatorIgnored

import ObjectIntlCollatorPunctCompare
import Test262IntlLocaleCut
import Test262PromiseMethodLex

/-!
Distinguish omission from an own explicit undefined. Read both arrow
heads with the no-LineTerminator restriction and bind the expected
value to the actual resolved property read by the comparison branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorPunct
open Values Objects


open Intl.CollatorPunct
open Intl.Options (ascii)
open PromiseMethod (Reader take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '?' then some (.symbol (.word "?"),cs)
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Mode where
  | explicit | defaults | compare
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Program where
  | explicit | defaults (values : List Bool) | compare
  deriving Lean.ToExpr, Repr

def same : Words := [.word "assert",.dot,.word "sameValue",.lp]
def init : Words := [.word "new",.word "Intl",.dot,.word "Collator",.lp]
def supplied : Words :=
  init ++ [.word "locale",.comma,.lc,.word name,.rc,.rp]
def resolved : Words := [.dot,.word "resolvedOptions",.lp,.rp,.dot,.word name]

def label : Language → String
  | .english => "English"
  | .thai => "Thai"
  | .japanese => "Japanese"

def fallback (l : Language) (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← take (same ++ [.lp] ++ init ++ [.str (ascii l.tag),.rp,.rp] ++ resolved ++ [.comma]) ts
  let (b,ts) ← match ts with
    | ⟨.word "true",_⟩::rest => some (true,rest)
    | ⟨.word "false",_⟩::rest => some (false,rest)
    | _ => none
  let msg := label l ++ " default ignorePunctuation to " ++ (if b then "true" else "false")
  return (b,← take [.comma,.str (ascii msg),.rp,.semi] ts)

def arrow (n : String) (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::⟨.lc,_⟩::rest ← take [.rb,.dot,.word "forEach",.lp,.lp,.word n,.rp] ts | none
  return rest

def point (x : Mark) : Words :=
  let label := match x with | .space => "space" | .star => "star"
  same ++ [.word "col",.dot,.word "compare",.lp,.str [],.comma,.str x.input,.rp,.comma,
    .word "expected",.comma,.str (ascii ("Compare to " ++ label)),.rp,.semi]

def body (test : Bool) : Words :=
  if test then [.word "let",.word "col",.eq] ++ supplied ++
    [.semi,.word "let",.word "expected",.eq,.word "col"] ++ resolved ++
    [.word "?",.number 0,.colon,.minus,.number 1,.semi] ++ point .space ++ point .star
  else same ++ [.lp] ++ supplied ++ [.rp] ++ resolved ++ [.comma,.word name,.rp,.semi]

def loops (ts : Tokens) : Option Program := do
  let ts ← take ([.lb] ++ (languages.map fun l => Lexeme.str (ascii l.tag)).intersperse .comma) ts
  let ts ← take [.lb] (← arrow "locale" ts)
  let (test,ts) := match ts with
    | ⟨.word "undefined",_⟩::⟨.comma,_⟩::rest => (true,rest)
    | _ => (false,ts)
  let ts ← arrow name (← take [.word "true",.comma,.word "false"] ts)
  let [] ← take (body test ++ [.rc,.rp,.semi,.rc,.rp,.semi]) ts | none
  return if test then .compare else .explicit

def parse : Tokens → Option Program
  | ts@(⟨.lb,_⟩::_) => loops ts
  | ts => do
    let (a,t) ← fallback .english ts
    let (b,t) ← fallback .thai t
    let (c,[]) ← fallback .japanese t | none
    return .defaults [a,b,c]

end JsProof.Test262.IntlCollatorPunct

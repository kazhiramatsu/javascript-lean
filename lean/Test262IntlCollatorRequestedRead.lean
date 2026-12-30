import ObjectIntlCollatorRequestedOptions
import Test262IntlNumeralLex
import Test262IntlLocaleCut

/-!
Keep contiguous operators distinct. Accept exactly two nested
forEach grammars. Diagnostic strings have no free references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorRequested
open Values Objects


open Intl.Options (ascii)
open Intl.CollatorRequested
open Intl.CollatorKeys (Literal)
open IntlNumeral.Read (text rows)
open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '>', '='::t => some (.symbol (.word ">="),t)
  | _,_ => PromiseMethod.extra line c cs
def lexAll := IntlLocaleCut.lexAll next

def extensions : List Extension :=
  [⟨true,false⟩,⟨false,false⟩,⟨true,true⟩,⟨false,true⟩]

inductive Program where
  | omitted (xs : List Text) (numeric found : Bool)
  | matrix (xs : List Field)
  deriving Lean.ToExpr, Repr

def bit : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def resolved : Words := [.dot,.word "resolvedOptions",.lp,.rp]
def make : Words := [.word "new",.word "Intl",.dot,.word "Collator",.lp]
def defaultTag : Words := make ++ [.rp] ++ resolved ++ [.dot,.word "locale"]
def startLoop (k : String) : Words :=
  [.dot,.word "forEach",.lp,.word "function",.lp,.word k,.rp,.lc]
def endLoop : Words := [.rc,.rp,.semi]
def assertSame : Words := [.word "assert",.dot,.word "sameValue",.lp]
def index (q : String) : Words := assertSame ++
  [.word "locale",.dot,.word "indexOf",.lp,.str (ascii q),.rp]

def endMessage (ts : Tokens) : Option Tokens := do
  let (_,t) ← text ts
  take [.rp,.semi] t

def message (ts : Tokens) : Option Tokens := take [.comma] ts >>= endMessage

def absent (q : String) (ts : Tokens) : Option Tokens := do
  message (← take (index q ++ [.comma,.minus,.number 1]) ts)

def omitted (ts : Tokens) : Option Program := do
  let (xs,t) ← rows text 4 (← take [.word "var",.word "extensions",.eq,.lb] ts)
  let t ← take ([.semi,.word "extensions"] ++ startLoop "extension" ++
    [.word "var",.word "defaultLocale",.eq] ++ defaultTag ++
    [.semi,.word "var",.word "collator",.eq] ++ make ++
    [.lb,.word "defaultLocale",.plus,.word "extension",.rb,.comma,.lc,.word "usage",
     .colon,.str (ascii "sort"),.rc,.rp,.semi]) t
  let read (k : String) : Words :=
    [.word "var",.word k,.eq,.word "collator"] ++ resolved ++ [.dot,.word k,.semi]
  let (expected,t) ← bit (← take (read "locale" ++ read "numeric" ++
    [.word "if",.lp,.word "numeric",.word "!==",.word "undefined",.rp,.lc] ++
    assertSame ++ [.word "numeric",.comma]) t)
  let (_,t) ← text (← take [.comma] t)
  let t ← endMessage (← take [.plus,.word "numeric",.plus] t)
  let t ← absent "-kn-true" (← absent "-kn-false" t)
  let (yes,t) ← bit (← take (index "-kn" ++ [.word ">=",.number 0,.comma]) t)
  let [] ← take ([.rc] ++ endLoop) (← message t) | none
  return .omitted xs expected yes
end JsProof.Test262.IntlCollatorRequested

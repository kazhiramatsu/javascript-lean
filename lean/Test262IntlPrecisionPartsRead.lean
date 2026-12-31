import Test262IntlSpeedLex
import Test262IntlPlainNumberLex
import ObjectIntlPrecisionPartsOptions

/-!
Only contiguous decimal tokens are Number literals. The percent
script supplies a local helper. The precision script calls deepEqual
from the pinned harness. No dynamic identifier lookup or spread.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPrecisionParts
open Values Objects


open Intl.Sign (Parts)
open Intl.PrecisionParts (Plan)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open IntlSpeed.Read (lit output)
open IntlPlainNumber (Literal signed)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  if JsProof.digit c then IntlRoundInput.next line c cs else IntlSpeed.next line c cs

def lexAll := IntlLocaleCut.lexAll next

structure Trial where
  argument : IntlPlainNumber.Literal
  expected : Parts
  deriving Lean.ToExpr, Repr

abbrev Group := Plan × List Trial

structure Program where
  helper : Bool
  groups : List Group
  deriving Lean.ToExpr, Repr

def localName : Plan → String
  | .percent => "nfStyle"
  | .unit => "nfUnit"
  | .three => "nf"
  | .fixed => "nfMin"
  | .one => "nfOne"

def digits (n : Nat) : Words := [.word "maximumSignificantDigits",.colon,.number n]

def options : Plan → Words
  | .percent => [.word "style",.colon,lit "percent"]
  | .unit => [.word "style",.colon,lit "unit",.comma,.word "unit",.colon,lit "percent"]
  | .three => digits 3
  | .fixed => [.word "minimumSignificantDigits",.colon,.number 3,.comma] ++ digits 3 ++ [.comma]
  | .one => digits 1

def construct (p : Plan) : Words :=
  [.word "const",.word (localName p),.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",
    .lp,lit "en-US",.comma,.lc] ++ options p ++ [.rc,.rp,.semi]

def comparison (helper : Bool) (p : Plan) (ts : Tokens) : Option (Trial × Tokens) := do
  let call : Words := if helper then [.word "verifyFormatParts",.lp]
    else [.word "assert",.dot,.word "deepEqual",.lp]
  let (x,t) ← signed (← take (call ++ [.word (localName p),.dot,.word "formatToParts",.lp]) ts)
  let (ps,t) ← output (← take [.rp,.comma] t)
  let (_,t) ← IntlNumeral.Read.text (← take [.comma] t)
  return (⟨x,ps⟩,← take [.rp,.semi] t)

def comparisons (helper : Bool) (p : Plan) : Nat → Reader (List Trial)
  | 0,t => some ([],t)
  | n+1,t => do
    let (x,t) ← comparison helper p t
    let (xs,t) ← comparisons helper p n t
    return (x::xs,t)

def groups (helper : Bool) : List (Plan × Nat) → Reader (List Group)
  | [],t => some ([],t)
  | (p,n)::ps,t => do
    let (xs,t) ← comparisons helper p n (← take (construct p) t)
    let (qs,t) ← groups helper ps t
    return ((p,xs)::qs,t)

def order (helper : Bool) : List (Plan × Nat) :=
  if helper then [(.percent,1),(.unit,1)] else [(.three,5),(.fixed,3),(.one,5)]

def parse (ts : Tokens) : Option Program := do
  let helper := match ts with
    | ⟨.word "function",_⟩::_ => true
    | _ => false
  let t ← if helper then take IntlSignParts.Read.helper ts else some ts
  let (gs,[]) ← groups helper (order helper) t | none
  return ⟨helper,gs⟩
end JsProof.Test262.IntlPrecisionParts

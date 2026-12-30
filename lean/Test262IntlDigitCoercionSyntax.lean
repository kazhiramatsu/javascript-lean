import Test262IntlDigitCoercionConversion
import Test262IntlConstructionSyntax

/-!
The table uses explicit pairs. No holes, computed keys or setters. Preserve the expected column independently of the source value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitCoercion
open Values Objects


open Objects.Intl.Digits.Operand
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Wanted where
  | num (n : Nat)
  | str (s : Text)
  deriving Lean.ToExpr, Repr, DecidableEq

def Wanted.value : Wanted → Objects.Value
  | .num n => ArrayCallback.indexValue n
  | .str s => Intl.Locales.text s

structure Trial where
  input : Source
  expected : Wanted
  deriving Lean.ToExpr, Repr

structure Program where
  mode : Mode
  trials : List Trial
  deriving Lean.ToExpr, Repr

namespace Read
def operand : Tokens → Option (Source × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.word "true",_⟩::t => some (.yes,t)
  | ⟨.number n,_⟩::t => some (.amount n,t)
  | ⟨.str s,_⟩::t =>
    if s = [50] then some (.two,t)
    else if s = ascii "auto" then some (.auto,t)
    else if s = ascii "stripIfInteger" then some (.strip,t)
    else none
  | ⟨.lc,_⟩::⟨.word method,_⟩::t => do
    let ⟨v,false⟩::t ← take [.colon,.word "function",.lp,.rp,.lc,.word "return"] t | none
    let t ← take [.semi,.rc,.rc] t
    match method,v with
    | "valueOf",.number 5 => return (.byNumber,t)
    | "toString",.str s => do
      guard (s = ascii "stripIfInteger")
      return (.byText,t)
    | _,_ => none
  | _ => none

def want : Tokens → Option (Wanted × Tokens)
  | ⟨.number n,_⟩::t => some (.num n,t)
  | ⟨.str s,_⟩::t => some (.str s,t)
  | _ => none

def rows : Nat → List Trial → Tokens → Option (List Trial × Tokens)
  | 0,_,_ => none
  | _+1,rev,⟨.rb,_⟩::t => some (rev.reverse,t)
  | n+1,rev,⟨.lb,_⟩::t => do
    let (x,t) ← operand t
    let (y,t) ← want (← take [.comma] t)
    let t ← take [.rb] t
    match t with
    | ⟨.rb,_⟩::tl => return ((⟨x,y⟩::rev).reverse,tl)
    | ⟨.comma,_⟩::tl => rows n (⟨x,y⟩::rev) tl
    | _ => none
  | _,_,_ => none
end Read
end JsProof.Test262.IntlDigitCoercion

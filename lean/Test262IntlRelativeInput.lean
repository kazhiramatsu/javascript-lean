import ObjectIntlRelativeCoercion
import Test262IntlConstructionSyntax
import Test262Decimal

/-!
The only object literals admitted carry no properties or precisely the
two data fields used by the conversion rule. A return followed by a
line terminator is rejected. Numeric conversion preserves negative zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelative
open Values Objects


open IntlConstruction.Read (assertion ascii)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

inductive Input where
  | datum (d : Datum)
  | literal (kind : Intl.Relative.Literal)
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.value : Input → Objects.Value
  | .datum d => .primitive d
  | .literal k => .object k.id

def tenth := Number.ofBits 0x3fb999999999999a

namespace Parse
def numeric (negative : Bool) : Reader Number
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 1000)
    let v := Number.ofNat n
    return (if negative then v.negate else v,t)
  | ⟨.tenths 0 1,_⟩::t => some (if negative then tenth.negate else tenth,t)
  | ⟨.word "Infinity",_⟩::t => some (if negative then .negInfinity else .posInfinity,t)
  | _ => none

def signed : Reader Number
  | ⟨.minus,_⟩::t => numeric true t
  | t => numeric false t

def literal : Reader Intl.Relative.Literal
  | ⟨.rc,_⟩::t => some (.empty,t)
  | ⟨.word method,_⟩::t => do
    guard (method = "toString" ∨ method = "valueOf")
    let text := method = "toString"
    let ⟨v,false⟩::t ← take [.lp,.rp,.lc,.word "return"] t | none
    let t ← take [.semi,.rc] t
    if v = .word "NaN" then
      let other := if text then "valueOf" else "toString"
      return (if text then .nanText else .nanValue,
        ← take [.comma,.word other,.colon,.word "undefined",.rc] t)
    guard (v = .number 7)
    return (if text then .sevenText else .sevenValue,← take [.rc] t)
  | _ => none

def input : Reader Input
  | ⟨.word "undefined",_⟩::t => some (.datum .undef,t)
  | ⟨.word "null",_⟩::t => some (.datum .null,t)
  | ⟨.word "NaN",_⟩::t => some (.datum (.number .nan),t)
  | ⟨.word "true",_⟩::t => some (.datum (.flag true),t)
  | ⟨.word "false",_⟩::t => some (.datum (.flag false),t)
  | ⟨.str s,_⟩::t => some (.datum (.text s),t)
  | ⟨.lc,_⟩::t => do
    let (v,t) ← literal t
    return (.literal v,t)
  | t => do
    let (n,t) ← signed t
    return (.datum (.number n),t)

def items {α : Type} (element : Reader α) : Nat → Reader (List α)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← element t
    if let ⟨.rb,_⟩::rest := t then return ([v],rest)
    let (xs,rest) ← items element n (← take [.comma] t)
    return (v::xs,rest)
end Parse
end JsProof.Test262.IntlRelative

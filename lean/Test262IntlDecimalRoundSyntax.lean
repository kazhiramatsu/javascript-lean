import ObjectIntlRoundSetup
import Test262IntlConstructionSyntax

/-!
Retain both table columns as UTF-16 strings. Repeated keys are rejected by the source reader. An option label may be present in the Script without being a recognized option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDecimalRound
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
open Intl.Round (Alphabet)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Atom where
  | word (v : Text)
  | number (n : Nat)
  | disabled
  deriving Lean.ToExpr, Repr, DecidableEq

def Atom.value : Atom → Objects.Value
  | .word s => .primitive (.text s)
  | .number n => ArrayCallback.indexValue n
  | .disabled => .primitive (.flag false)

abbrev Bag := List (String × Atom)
abbrev Cases := List (Text × Text)
def entries (xs : Bag) : Intl.Digits.Access.Entries := xs.map fun pair => (pair.1,pair.2.value)

structure Suite where
  options : Bag
  rows : Cases
  deriving Lean.ToExpr, Repr

structure Program where
  order : List Alphabet
  groups : List Suite
  deriving Lean.ToExpr, Repr

namespace Read
def numeric (k : String) := k = "minimumFractionDigits" || k = "maximumFractionDigits" ||
  k = "minimumSignificantDigits" || k = "maximumSignificantDigits" ||
  k = "minimumIntegerDigits" || k = "roundingIncrement" ||
  k = "minimumFractionDigitsDigits" || k = "maximumFractionDigitsDigits"

def option (key : String) : Reader Atom
  | ⟨.str s,_⟩::ts => do
    guard (key = "roundingMode" ∨ key = "roundingPriority" ∨ key = "trailingZeroDisplay")
    return (.word s,ts)
  | ⟨.number n,_⟩::ts => do
    guard (numeric key && decide (n ≤ 5000))
    return (.number n,ts)
  | ⟨.word "false",_⟩::ts => do
    guard (key = "useGrouping")
    return (.disabled,ts)
  | _ => none

def bag : Nat → Bag → Reader Bag
  | 0,_,_ => none
  | _+1,xs,⟨.rc,_⟩::t => some (xs.reverse,t)
  | n+1,xs,⟨.word name,_⟩::⟨.colon,_⟩::t => do
    guard (!xs.any fun pair => decide (pair.1 = name))
    let (v,t) ← option name t
    let acc := (name,v)::xs
    match t with
    | ⟨.rc,_⟩::tail => return (acc.reverse,tail)
    | ⟨.comma,_⟩::tail => bag n acc tail
    | _ => none
  | _,_,_ => none

def rows : Nat → Cases → Reader Cases
  | 0,_,_ => none
  | _+1,xs,⟨.rc,_⟩::t => some (xs.reverse,t)
  | n+1,xs,⟨.str k,_⟩::⟨.colon,_⟩::⟨.str want,_⟩::t => do
    guard (!xs.any fun pair => decide (k = pair.1))
    let acc := (k,want)::xs
    match t with
    | ⟨.rc,_⟩::tail => return (acc.reverse,tail)
    | ⟨.comma,_⟩::tail => rows n acc tail
    | _ => none
  | _,_,_ => none
end Read
end JsProof.Test262.IntlDecimalRound

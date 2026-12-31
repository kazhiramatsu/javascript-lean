import Test262IntlRoundInputLex

/-!
Only three constructor shapes, with ordinary primitive leaves.
Numeric dots belong to contiguous decimal tokens and the sign is a
separate prefix operator. No identifiers from expressions are evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainNumber
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open PromiseMethod (Reader take)
abbrev Words := List Lexeme
abbrev Tokens := Runtime.Tokens

def next := IntlRoundInput.next
def lexAll := IntlLocaleCut.lexAll next

structure Literal where
  minus : Bool
  raw : Text
  deriving Repr, Lean.ToExpr

structure Contrast where
  left : Literal
  right : Literal
  message : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | signs (first second : Contrast)
  | percent (initial target : Literal) (message : Text) (next : Contrast)
  | strings (pairs : List (Text × Text))
  deriving Repr, Lean.ToExpr

def newNF (name : String) : Words :=
  [.word "var",.word name,.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",.lp]

def declare (name : String) : Words := newNF name ++ [.rp,.semi]
def assertCall (same : Bool) : Words :=
  [.word "assert",.dot,.word (if same then "sameValue" else "notSameValue"),.lp]
def formatCall (name : String) : Words := [.word name,.dot,.word "format",.lp]

def operand (negative : Bool) : Reader Literal
  | ⟨.number n,_⟩::t => some (⟨negative,(Nat.toDigits 10 n).map Char.toNat⟩,t)
  | ⟨.word raw,_⟩::t => do
    guard ((bytes raw).head?.any JsProof.digit)
    return (⟨negative,ascii raw⟩,t)
  | _ => none

def signed : Reader Literal
  | ⟨.minus,_⟩::t => operand true t
  | ts => operand false ts

def formattedBy (name : String) (ts : Tokens) : Option (Literal × Tokens) := do
  let (x,t) ← signed (← take (formatCall name) ts)
  return (x,← take [.rp] t)

def message (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩::t ← take [.comma] ts | none
  return (s,← take [.rp,.semi] t)

def contrast (name : String) (ts : Tokens) : Option (Contrast × Tokens) := do
  let (x,t) ← formattedBy name (← take (assertCall false) ts)
  let (y,t) ← formattedBy name (← take [.comma] t)
  let (msg,t) ← message t
  return (⟨x,y,msg⟩,t)
end JsProof.Test262.IntlPlainNumber

import ObjectIntlConstraint
import Test262IntlLocaleRangeLex
import Test262IntlLocaleRangeNumbers

/-!
Extend the checked options grammar with contiguous decimal fractions.
The reserved marker contains the full significand and count of decimal
places. A trailing diagnostic template uses the existing single-binding
lexer. A separated decimal point cannot be rejoined by this scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInvalidOptions
open Values Objects


open Intl.Constraint (Column)
abbrev Tokens := Runtime.Tokens

structure Program where
  column : Column
  emptyLocales : Bool
  loop : Bool
  values : List Objects.Value
  deriving Repr, Lean.ToExpr

namespace Read

def digits (n places : Nat) : List Char → Nat × Nat × List Char
  | [] => (n,places,[])
  | c::t =>
    if digit c then digits (n*10 + (c.toNat-48)) (places+1) t else (n,places,c::t)

def fraction (c : Char) (cs : List Char) : Option (Nat × Nat × List Char) := do
  guard (digit c && !(c = '0' && cs.head?.any digit))
  let (n,_,'.'::t) := digits (c.toNat-48) 1 cs | none
  let (m,places,t) := digits n 0 t
  guard (0 < places ∧ places ≤ 12 ∧ m ≤ 9007199254740991)
  guard (!t.head?.any idPart && t.head? != some '.')
  return (m,places,t)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,'`'::cs => IntlLocaleRange.scan (n+1) line ('`'::cs)
  | n+1,line,c::cs => do
    if let some (m,p,t) := fraction c cs then
      return ⟨.word "#decimal",line⟩::⟨.number m,false⟩::⟨.number p,false⟩::(← scan n false t)
    let (part,t) ← PromiseMethod.extra line c cs
    return part.emit line (← scan n part.after t)
end Read

def lexAll (body : String) : Result Tokens :=
  let input := bytes body
  match Read.scan (input.length+1) false input with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported option literal token"
end JsProof.Test262.IntlInvalidOptions

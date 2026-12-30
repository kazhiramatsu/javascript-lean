import ObjectIntlLegacy
import Test262PromiseMethodLex

/-!
An untagged, substitution-free template is used only as the exact
source passed to the fresh realm. Admit unescaped printable ASCII,
LF and tab. No normalization or interpolation is silently dropped.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


open Intl.Legacy (Family)
abbrev Tokens := Runtime.Tokens

inductive Variant where
  | base | property | realm
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Action where
  | proxy (typeName : Text)
  | someKey
  | present
  | details
  | distinct (inner : Text)
  deriving Repr, Lean.ToExpr

def Action.variant : Action → Variant
  | .details => .property
  | .distinct _ => .realm
  | _ => .base

structure Program where
  family : Family
  action : Action
  label : Text
  deriving Repr, Lean.ToExpr

namespace Read

def raw : List Char → Option (Text × List Char)
  | [] => none
  | '`' :: more => some ([],more)
  | c :: more => do
    guard (c != '$' && c.toNat != 92 && (c.toNat == 10 || c.toNat == 9 ||
      (32 ≤ c.toNat && c.toNat < 127)))
    let (s,t) ← raw more
    return (c.toNat::s,t)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (s,t) ← raw cs
    return ⟨.word "#source",line⟩ :: ⟨.str s,false⟩ :: (← scan n false t)
  | n+1,line,c::cs => do
    let (part,t) ← PromiseMethod.extra line c cs
    let rest ← scan n part.after t
    return part.emit line rest

def family : PromiseMethod.Reader Family
  | ⟨.word "Intl",_⟩::⟨.dot,_⟩::⟨.word "DateTimeFormat",_⟩::t => some (.date,t)
  | ⟨.word "Intl",_⟩::⟨.dot,_⟩::⟨.word "NumberFormat",_⟩::t => some (.number,t)
  | _ => none

end Read

def lexAll (body : String) : Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Intl fallback token"

end JsProof.Test262.IntlFallback

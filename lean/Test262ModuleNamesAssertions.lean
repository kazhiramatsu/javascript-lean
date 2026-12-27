import Test262ModuleNamesTerms

/-!
A thrown value must come from the checked operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def callback : Tokens → Option Tokens
  | ⟨.word "function",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => some ts
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: ts => some ts
  | _ => none

def thrown : Reader Assertion
  | ⟨.word name,_⟩ :: ⟨.comma,_⟩ :: ts => do
    guard (name == "TypeError" || name == "ReferenceError")
    let e ← Runtime.errorName name
    let body ← callback ts
    let (t,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest) ← writeMember body <|> term body | none
    return (.throws e t,← closeAssertion rest)
  | _ => none

-- Only intrinsically boolean operations can match a bare assertion.
def boolean (ts : Tokens) : Option (Term × Tokens) := do
  let (t,tail) ← term ts
  match t with
  | .property _ _ _ .has | .property _ _ _ (.erase _) |
    .property _ _ _ (.put false _) => return (t,tail)
  | _ => none

def invert : Reader Term
  | ⟨.lp,_⟩ :: ts => do
    let (t,⟨.rp,_⟩ :: tail) ← boolean ts | none
    return (t,tail)
  | ts => do
    -- !0 in ns negates the key. Only a reflected boolean is allowed
    -- without parentheses after !.
    let (t,tail) ← reflected ts
    match t with
    | .property _ _ _ .has | .property _ _ _ (.erase _) |
      .property _ _ _ (.put false _) => return (t,tail)
    | _ => none

def assertion : Reader Assertion
  | ⟨.dot,_⟩ :: ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: ts => do
    if name == "throws" then return ← thrown ts
    guard (name == "sameValue" || name == "notSameValue")
    let (l,⟨.comma,_⟩ :: rhs) ← term ts | none
    let (r,tail) ← term rhs
    return (.same (name == "sameValue") l r,← closeAssertion tail)
  | ⟨.lp,_⟩ :: ⟨.bang,_⟩ :: ts => do
    let (t,tail) ← invert ts
    return (.same true t (.literal (.flag false)),← closeAssertion tail)
  | ⟨.lp,_⟩ :: ts => do
    let (t,tail) ← boolean ts
    return (.same true t (.literal (.flag true)),← closeAssertion tail)
  | _ => none

end Parse

end JsProof.Test262.ModuleNames

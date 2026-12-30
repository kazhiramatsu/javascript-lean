import Test262IntlSignPartsRead

/-!
Literal strings and part arrays share the same presentation vocabulary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlExponent
open Values Objects


open Intl.Sign (Parts)

inductive Answer where
  | string (value : Text)
  | array (values : Parts)
  deriving Repr, Lean.ToExpr, DecidableEq

def answer (parts : Bool) (xs : Parts) : Answer :=
  if parts then .array xs else .string (xs.flatMap Prod.snd)

abbrev Tokens := Runtime.Tokens

def readAnswer (parts : Bool) (ts : Tokens) : Option (Answer × Tokens) := do
  if parts then
    let (ps,t) ← IntlSignParts.Read.value ts
    return (.array ps,t)
  let (x,t) ← IntlSign.Read.text ts
  return (.string x,t)

def start (parts : Bool) (ts : Tokens) :=
  if parts then PromiseMethod.take IntlSignParts.Read.helper ts else some ts
end JsProof.Test262.IntlExponent

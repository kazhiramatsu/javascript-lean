import Test262PromiseMethodLex

/-!
Only the two proposal members form a dictionary combinator. Keep them separate from the ES2025 Promise namespace. Tokens come from the shared Promise method scanner and include line-terminator information.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionary
open Values


inductive Variant where
  | all
  | settled
  deriving DecidableEq, Repr, Lean.ToExpr

def Variant.label : Variant → String
  | .all => "allKeyed"
  | .settled => "allSettledKeyed"

abbrev Tokens := Runtime.Tokens
def lexAll := PromiseMethod.lexAll

namespace Read
open PromiseMethod (take)

def name : Tokens → Option (Variant × Tokens)
  | ⟨.word "allKeyed",_⟩::rest => some (.all,rest)
  | ⟨.word "allSettledKeyed",_⟩::rest => some (.settled,rest)
  | _ => none

def member (ts : Tokens) : Option (Variant × Tokens) := do
  name (← take [.word "Promise",.dot] ts)

def invoke (ts : Tokens) : Option (Variant × Tokens) := do
  let (v,ts) ← member ts
  return (v,← take [.lp] ts)

def call (ts : Tokens) : Option (Variant × Tokens) := do
  let (v,ts) ← member ts
  return (v,← take [.dot,.word "call",.lp] ts)

end Read

end JsProof.Test262.PromiseDictionary

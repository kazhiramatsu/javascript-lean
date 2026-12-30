import Test262IntlConstructionRun
import Test262Reflexivity

/-!
Retain the lexical distinction between an instance and the constructor.
The intermediate binding actualPrototype must refer to precisely the
allocated obj used by the subsequent extensibility test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInstance
open Values Objects


open Intl (Service Request)
open PromiseMethod (take message)
open IntlConstruction.Read (assertion service instanceExpr)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlConstruction.lexAll

inductive Program where
  | constructor (service : Service)
  | allocated (service : Service) (request : Request) (expected : Option Service)
  deriving Repr, Lean.ToExpr

namespace Read

def parent : List JsProof.Test262.Runtime.Lexeme :=
  [.word "Object",.dot,.word "getPrototypeOf",.lp]

def constructor (ts : Tokens) : Option Program := do
  let (s,t) ← service (← take parent ts)
  let t ← take [.rp,.semi] t
  let [] ← message (← take (assertion ++ [.word "proto",.comma,.word "Function",.dot,
    .word "prototype"]) t) | none
  return .constructor s

def probes (ts : Tokens) : Option (Option Service × Tokens) := do
  if let ⟨.word "var",_⟩::t := ts then
    let t ← take ([.word "actualPrototype",.eq] ++ parent ++ [.word "obj",.rp,.semi]) t
    let (s,t) ← service (← take (assertion ++ [.word "actualPrototype",.comma]) t)
    return (some s,← message (← take [.dot,.word "prototype"] t))
  return (none,ts)

def allocated (ts : Tokens) : Option Program := do
  let (s,r,t) ← instanceExpr ts
  let (expected,t) ← probes (← take [.semi] t)
  let [] ← message (← take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",
    .lp,.word "obj",.rp] t) | none
  return .allocated s r expected
end Read

def parse : Tokens → Option Program
  | ⟨.word "var",_⟩::⟨.word "proto",_⟩::⟨.eq,_⟩::ts => Read.constructor ts
  | ⟨.word "var",_⟩::⟨.word "obj",_⟩::⟨.eq,_⟩::ts => Read.allocated ts
  | _ => none

end JsProof.Test262.IntlInstance

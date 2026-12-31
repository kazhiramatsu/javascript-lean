import Test262FunctionRestNamesCalls

/-! The visible declarations come from a fixed sequence of distinct names. The strict helper is optional. Require total token coverage. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def catalog : List (String × Form) :=
  [("f1",.arrow),("f2",.arrow),("f3",.arrow),("g1",.ordinary),("g2",.ordinary),("g3",.ordinary)]

def blocks : List (String × Form) → Tokens → Option (List Case × Tokens)
  | [],ts => some ([],ts)
  | (id,k)::ks,ts => do
    if let some (b,t) := declaration id k ts then
      let (cs,t) ← probes id b 4 t
      guard (!cs.isEmpty)
      let (more,t) ← blocks ks t
      return (cs ++ more,t)
    blocks ks ts

structure Program where
  calls : List Case
  invalid : Option (List Name)
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (cs,t) ← blocks catalog ts
  guard (!cs.isEmpty)
  if t.isEmpty then return ⟨cs,none⟩
  return ⟨cs,some (← helper t)⟩

end JsProof.Test262.FunctionRestNames

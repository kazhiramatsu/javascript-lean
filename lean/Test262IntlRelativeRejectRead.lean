import Test262IntlRelativeCalls

/-!
RangeError and TypeError assertions. Restrict each closing arrow body
to a single call. The line before the arrow itself is significant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseMethod (take message)
open JsProof.Test262.Runtime (Lexeme)

inductive Case where
  | unit (xs : List Input) (symbolMethod : Method)
  | nonfinite (xs : List (Input × Text))
  | symbol
  deriving Repr, Lean.ToExpr

structure Program where
  probe : Method
  invoked : Method
  test : Case
  deriving Repr, Lean.ToExpr

abbrev lexAll := PromiseMethod.lexAll

namespace Parse
def label (t : Tokens) : Option ((Input × Text) × Tokens) := do
  let (v,t) ← input (← take [.lb] t)
  let ⟨.comma,_⟩::⟨.str label,_⟩::⟨.rb,_⟩::t := t | none
  return ((v,label),t)

def symbol (unitPosition : Bool) (ts : Tokens) : Option Method := do
  let t ← take [.word "const",.word "symbol",.eq,.word "Symbol",.lp,.rp,.semi] ts
  let (m,t) ← raises "TypeError" t
  let args := if unitPosition then [Lexeme.number 0,.comma,.word "symbol"]
    else [.word "symbol",.comma,second]
  let [] ← message (← take (args ++ [.rp]) t) | none
  return m

def badUnit (ts : Tokens) : Option (Method × Case) := do
  let (xs,t) ← items input 48 (← take values ts)
  let t ← loop [.word "value"] (← take [.semi] t)
  let (m,t) ← raises "RangeError" t
  let t ← take [.number 0,.comma,.word "value",.rp,.comma,.word "String",.lp,.word "value",
    .rp,.rp,.semi,.rc] t
  return (m,.unit xs (← symbol true t))

def badNumber (ts : Tokens) : Option (Method × Case) := do
  let (rows,t) ← items label 24 (← take values ts)
  let t ← loop [.lb,.word "value",.comma,.word "name",.rb] (← take [.semi] t)
  let (m,t) ← raises "RangeError" t
  let [] ← take [.word "value",.comma,second,.rp,.comma,.word "name",.rp,.semi,.rc] t | none
  return (m,.nonfinite rows)

end Parse

def parse (ts : Tokens) : Option Program := do
  let (probe,ts) ← Parse.setup ts
  if let some m := Parse.symbol false ts then return ⟨probe,m,.symbol⟩
  let (m,test) ← Parse.badNumber ts <|> Parse.badUnit ts
  return ⟨probe,m,test⟩
end JsProof.Test262.IntlRelative

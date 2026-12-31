import Test262FunctionStrictCallerTokens

/-! Bind both callback references to distinct strict declarations and reject a mismatching callback name or reference. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStrictCaller
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open ThrowType (Accessors Store Invocation invoke pair proto initial functionObject standard splitLayout
  thrower callable addRestricted installed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def assertion (id callback : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let ⟨.word kind,_⟩::t ← take [.word "assert",.dot,.word "throws",.lp] (← declaration id ts)
    | none
  guard (kind = "TypeError" ∨ kind = "RangeError")
  let t ← take [.comma,.word "function",.word callback,.lp,.rp,.lc,.word id,.dot] t
  let (k,t) ← field t
  let (write,t) := match take [.eq,.word "undefined"] t with
    | some t => (true,t)
    | _ => (false,t)
  let t ← take [.semi,.rc,.rp,.semi] t
  return (⟨k,write,decide (kind = "TypeError")⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← assertion "bar" "barCaller" ts
  let (y,[]) ← assertion "baz" "bazCaller" t | none
  return ⟨x,y⟩

end JsProof.Test262.FunctionStrictCaller

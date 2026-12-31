import Test262ArgumentLengthViewTokens

/-! The loop reads from its own arguments object. Insist on an unbroken postfix increment and a positive bound within the updated length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def emptyProbe (ts : Tokens) : Option (Count × Tokens) := do
  let id := "test_JSOP_ARGCNT"
  let (n,t) ← opening id ts
  let (x,y,t) ← lengthChecks t
  return (⟨n,x,y⟩,← take [.rp,.semi] (← exitScope id t))

def applyProbe (ts : Tokens) : Option (Transfer × Tokens) := do
  let id := "test_js_fun_apply"
  let (n+1,t) ← opening id ts | none
  let (x,y,t) ← lengthChecks (← enterScope "fun" t)
  let ⟨.str first,_⟩::t ← take [.word "arguments",.lb,.number 0,.rb,.comma] (← same t) | none
  let t ← take [.rp,.semi,.word "for",.lp,.word "var",.word "i",.eq,.number 1,.semi,
    .word "i",.word "<"] t
  let ⟨.number (last+1),_⟩::t := t | none
  guard (last ≤ n)
  let t ← tight (← take [.semi,.word "i"] t)
  let t ← same (← take [.increment,.rp] t)
  let t ← take [.word "arguments",.lb,.word "i",.rb,.comma,.word "undefined",.rp,.semi,.rc] t
  let t ← take [.word "fun",.dot,.word "apply",.lp,.word "null",.comma,.word "arguments",.rp,.semi] t
  let ⟨.str initial,_⟩::t ← exitScope id t | none
  return (⟨n,x,y,initial,first,last⟩,← take [.rp,.semi] t)

def shortProbe (useLocale : Bool) (ts : Tokens) : Option (View × Tokens) := do
  let id := if useLocale then "test_array_toString_sub_2" else "test_array_toString_sub_1"
  let method := if useLocale then "toLocaleString" else "toString"
  let (1,t) ← define (.str lengthKeyText) (← enterScope id ts) | none
  let t ← if useLocale then some t else
    take [.word "arguments",.dot,.word "join",.eq,.lb,.rb,.dot,.word "join",.semi] t
  let ⟨.str expected,_⟩::t ← take [.lb,.rb,.dot,.word method,.dot,.word "call",.lp,
    .word "arguments",.rp,.comma] (← same t) | none
  let t ← exitScope id (← take [.rp,.semi] t)
  let ⟨.number y,_⟩::t ← take [.number 1,.comma] t | none
  guard (y ≤ 128)
  return (⟨y,expected⟩,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (c,t) ← emptyProbe ts
  let (a,t) ← applyProbe t
  let (j,t) ← shortProbe false t
  let (l,[]) ← shortProbe true t | none
  return ⟨c,a,j,l⟩

end JsProof.Test262.ArgumentLengthView

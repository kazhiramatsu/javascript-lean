import Test262PromiseDictionaryCallbacksSyntax

/-!
Each counter starts at zero. Parse the result callback and all the caller's checks, including the constructor receiver assertion, the two pushed values, a possible count before enumeration, and a pair of final counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryCallbacks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
namespace Read
open PromiseMethod (take message sameLine)
open PromiseDictionary.Read (call)

def recordCalls (ts : Tokens) : Option Tokens := do
  let t ← counter "resolveCallCount" ts
  take [.word "var",.word "resolveValues",.eq,.lb,.rb,.semi,.word "Promise",.dot,
    .word "resolve",.eq,.word "Test262Error",.dot,.word "thrower",.semi] t

def constructor (stem : String) (ts : Tokens) :
    Option (List PromiseDictionary.Check.Test × Tokens) := do
  let t ← take [.word "function",.word "Constructor",.lp,.word "executor",.rp,.lc,
    .word "function",.word "resolve",.lp,.word "result",.rp,.lc] ts
  let (proofs,t) ← PromiseDictionary.Check.Read.checks "result" 13 (← bump (stem ++ "StartCount") t)
  let .same (.parent none) (.scalar .null) :: _ := proofs | none
  let t ← take [.rc,.word "executor",.lp,.word "resolve",.comma,.word "Test262Error",
    .dot,.word "thrower",.rp,.semi,.rc,.word "Constructor",.dot,.word "resolve",.eq,
    .word "function",.lp] (← bump (stem ++ "EndCount") t)
  return (proofs,t)

def recorded (ix : Nat) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word "resolveValues",.lb,.number ix,.rb,.comma] (← equal ts) | none
  return (n,← message t)

def relay (ts : Tokens) : Option (Variant × Body × Tokens) := do
  let t ← take [.word "value",.rp,.lc] ts
  let t ← message (← take [.word "this",.comma,.word "Constructor"] (← equal t))
  let t ← take [.word "resolveValues",.dot,.word "push",.lp,.word "value",.rp,.semi,
    .word "return"] (← bump "resolveCallCount" t)
  guard (sameLine t)
  let t ← take [.lc,.word "then",.colon,.word "function",.lp,.word "onFulfilled",.rp,
    .lc,.word "onFulfilled",.lp,.word "value",.rp,.semi,.rc,.rc,.semi,.rc,.semi] t
  let (op,t) ← call t
  let ⟨.number x,_⟩::t ← take [.word "Constructor",.comma,.lc,.word "first",.colon] t | none
  let ⟨.number y,_⟩::t ← take [.comma,.word "second",.colon] t | none
  let (count,t) ← checkpoint "resolveCallCount" (← take [.rc,.rp,.semi] t)
  let (a,t) ← recorded 0 t
  let (b,t) ← recorded 1 t
  return (op,.delegated ⟨x,y,count,a,b⟩,t)

def ordinary (stem : String) (saved : Bool) (ts : Tokens) : Option (Variant × Body × Tokens) := do
  let ⟨.word x,_⟩::t := ts | none
  guard (x = "v" ∨ x = "value")
  let t ← take [.rp,.lc,.word "return"] t
  guard (sameLine t)
  let t ← take [.word x,.semi,.rc,.semi] t
  let savedFn := take [.word "var",.word "aOnFulfilled",.semi] t
  let t ← take [.word "var",.word "input",.eq,.lc] (savedFn.getD t)
  let (xs,t) ← entries savedFn.isSome saved 4 [] t
  let check := checkpoint (stem ++ "StartCount") t
  let (op,t) ← call ((check.map Prod.snd).getD t)
  let t ← take [.word "Constructor",.comma,.word "input",.rp,.semi] t
  return (op,.inline xs (check.map Prod.fst),t)

end Read

def parse (ts : Tokens) : Option Program := do
  let saved := PromiseDictionary.Read.declareError ts
  let t := saved.getD ts
  let stem := if (Read.counter "resultStartCount" t).isSome then "result" else "resolve"
  let t ← Read.counter (stem ++ "EndCount") (← Read.counter (stem ++ "StartCount") t)
  let poison := Read.recordCalls t
  let (tests,t) ← Read.constructor stem (poison.getD t)
  let (op,body,t) ← if poison.isSome then Read.relay t else Read.ordinary stem saved.isSome t
  let (a,t) ← Read.checkpoint (stem ++ "StartCount") t
  let (b,[]) ← Read.checkpoint (stem ++ "EndCount") t | none
  return ⟨op,saved.isSome,tests,body,a,b⟩
end JsProof.Test262.PromiseDictionaryCallbacks

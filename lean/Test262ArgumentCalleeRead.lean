import Test262ArgumentCalleeTerms

/-! A closed declaration sequence. All call sites, assertion operands, key names and descriptor aliases are bound to their declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentCallee
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def simple : Reader Access := fun ts => do
  let t ← declaration "bar" true ts
  let (a,t) ← absent (← consume (same ++ [.word "bar",.lp,.rp,.dot,.word "caller",.comma]) t)
  let (b,t) ← error (← consume [.word "assert",.dot,.word "throws",.lp] t)
  let t ← consume [.word "function",.word "barCallee",.lp,.rp,.lc,.word "bar",.lp,.rp,
    .dot,.word "callee",.semi,.rc,.rp,.semi] t
  let t ← declaration "baz" false t
  let (c,t) ← returned (← consume (same ++ [.word "baz",.lp,.rp,.dot,.word "callee",.comma]) t)
  return (⟨a,b,c⟩,t)

def identity (ts : Input) : Option Inspector := do
  let t ← declaration "strictMode" true ts
  let t ← consume (desc "canonicalTTE" ++ [.word "strictMode",.lp,.rp,.comma,.str (ascii "callee"),
    .rp,.dot,.word "get",.semi,.word "var",.word "args",.eq,.word "strictMode",.lp,.rp,.semi]) t
  let t ← consume (desc "argsCaller" ++ [.word "args",.comma,.str (ascii "caller"),.rp,.semi]) t
  let (a,t) ← absent (← consume (same ++ [.word "argsCaller",.comma]) t)
  let t ← consume (desc "argsCallee" ++ [.word "args",.comma,.str (ascii "callee"),.rp,.semi]) t
  let (b,t) ← contains "get" t
  let (c,t) ← contains "set" t
  let [] ← consume (compare "get" ++ compare "set") t | none
  return ⟨a,b,c⟩

end JsProof.Test262.ArgumentCallee

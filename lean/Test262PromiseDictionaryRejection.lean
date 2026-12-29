import Test262PromiseDictionarySyntax
import Test262GeneratorMetaRealm

/-!
Read the asynchronous rejection handler and retain which local expression supplies the second operand of SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Expect where
  | saved | fresh | absent
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take sameLine message)

def startAsync (ts : Tokens) : Option Tokens := do
  let t ← take [.word "asyncTest",.lp,.word "function",.lp,.rp,.lc,.word "return"] ts
  guard (sameLine t)
  return t

def declareError := take [.word "var",.word "error",.eq,.word "new",
    .word "Test262Error",.lp,.rp,.semi]

def onReject (ts : Tokens) : Option Expect := do
  let t ← take [.rp,.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.word "throw"] ts
  guard (sameLine t)
  let ⟨.str _,_⟩::t ← take [.word "new",.word "Test262Error",.lp] t | none
  let t ← take [.rp,.semi,.rc,.comma,.word "function",.lp,.word "reason",.rp,.lc] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "reason",.comma] t
  let (expected,t) ← match t with
    | ⟨.word "error",_⟩::rest => some (Expect.saved,rest)
    | ⟨.word "undefined",_⟩::rest => some (Expect.absent,rest)
    | _ => (take [.word "new",.word "Test262Error",.lp,.rp] t).map (fun t => (Expect.fresh,t))
  let [] ← take [.rc,.rp,.semi,.rc,.rp,.semi] (← message t) | none
  return expected

end Read

end JsProof.Test262.PromiseDictionary

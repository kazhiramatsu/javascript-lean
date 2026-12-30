import Test262ErmClosedAttempt

/-!
Check both async functions and the assertion arrow, including restricted line terminators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmClosed
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)

abbrev Program := Op
namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName beginStack nat literal use guardedCall)

def asyncHead (ts : Tokens) : Option Tokens := do
  let t ← tokens [.word "async"] ts
  let ⟨.word "function",false⟩ :: t := t | none
  some t

def harness (ts : Tokens) : Option Tokens := do
  let t ← tokens [.word "asyncTest",.lp] ts
  tokens [.lp,.rp,.lc] (← asyncHead t)

def close :=
  tokens [.word "await",.word "stack",.dot,.word "disposeAsync",.lp,.rp,.semi]

def post : Tokens → Option (Op × Tokens)
  | ⟨.word "let",_⟩::ts => do
    let t ← tokens [.word "newStack",.eq,.word "stack",.dot,.word "move",.lp,.rp,.semi] ts
    pure (.move,t)
  | ⟨.word "stack",_⟩::⟨.dot,_⟩::⟨.word "defer",_⟩::ts => do
    let t ← tokens [.lp,.lp,.rp] ts
    let ⟨.arrow,false⟩ :: t := t | none
    pure (.defer,← tokens [.lc,.rc,.rp,.semi] t)
  | ⟨.word "stack",_⟩::⟨.dot,_⟩::⟨.word "adopt",_⟩::ts => do
    let (n,t) ← nat (← tokens [.lp] ts)
    let t ← tokens [.comma,.word "function",.lp,.word "v",.rp,.lc,.word "return"] t
    let ⟨.word "v",false⟩ :: t := t | none
    pure (.adopt n,← tokens [.rc,.rp,.semi] t)
  | _ => none

def body (ts : Tokens) : Option (Op × Tokens) := do
  let t ← beginStack .async ts
  match t with
  | ⟨.word "const",_⟩ :: _ =>
    let (r,t) ← literal .async "disposable" t
    pure (.use r,← use "disposable" (← close t))
  | _ => post (← close t)

def wrapped (ts : Tokens) : Option Op := do
  let (name,t) ← takeName (← asyncHead (← harness ts))
  let (op,t) ← body (← tokens [.lp,.rp,.lc] t)
  let t ← tokens [.rc,.semi,.word "await"] t
  let (_,t) ← guardedCall "throwsAsync" "ReferenceError" name t
  let [] ← tokens [.rc,.rp,.semi] t | none
  some op
end Decode
abbrev parse := Decode.wrapped

end JsProof.Test262.ErmClosed

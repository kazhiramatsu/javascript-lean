import Test262AsyncEvalParamsHead
import Test262AsyncEvalParamsInner

/-!
Require the old-value snapshot, original callee reference and every assertion. Both callback orders are supported. The asynchronous client and the direct assert.throws client have disjoint activation requirements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
open Destructuring.Read (take)

def Read.error : Reader Constructor
  | ⟨.word "SyntaxError",_⟩ :: t => some (.syntax,t)
  | ⟨.word "TypeError",_⟩ :: t => some (.type,t)
  | ⟨.word "ReferenceError",_⟩ :: t => some (.reference,t)
  | _ => none

def Read.property (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "globalThis",.dot,
    .word "arguments",.comma,.word "oldArguments"] ts
  if let ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: t := t then return ← take [.rp,.semi] t
  take [.rp,.semi] t

def Read.checkError (ts : Tokens) : Option (Constructor × Tokens) := do
  let (expected,t) ← error (← take [.word "assert",.lp,.word "error",.word "instanceof"] ts)
  return (expected,← take [.rp,.semi] t)

def Read.reference (form : Form) (ts : Tokens) : Option Tokens := do
  let t ← if form == .method then take [.word "o",.dot] ts else some ts
  take [.word "f"] t

def Read.now (form : Form) (ts : Tokens) : Option Constructor := do
  let (expected,t) ← error (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let t ← reference form (← take [.comma] t)
  let [] ← property (← take [.rp,.semi] t) | none
  return expected

def Read.checks (ts : Tokens) : Option ((Order × Constructor) × Tokens) := do
  if let some t := property ts then
    let (expected,t) ← checkError t
    return ((.propertyFirst,expected),t)
  let (expected,t) ← checkError ts
  return ((.exceptionFirst,expected),← property t)

def Read.later (form : Form) (ts : Tokens) : Option (Order × Constructor) := do
  let t ← take [.lp,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "error"]
    (← reference form ts)
  let (result,t) ← checks (← take [.lc] (← mark .arrow t))
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
    | none
  return result

def parse (promise : Bool) (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "oldArguments",.eq,.word "globalThis",.dot,
    .word "arguments",.semi] ts
  let (target,t) ← Read.target t
  guard (target.generator != promise)
  if promise then
    let (order,expected) ← Read.later target.form t
    return ⟨target,.rejection order,expected⟩
  return ⟨target,.immediate,← Read.now target.form t⟩

end JsProof.Test262.AsyncEvalParams

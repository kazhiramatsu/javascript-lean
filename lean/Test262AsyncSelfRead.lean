import Test262AsyncSelfRun

/-!
Full Script syntax. Synchronous callbacks, helper argument calls and returned function values are distinct. The only accepted continuations are the direct calls and matching assertions in the grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)

namespace Decode
open AsyncFromSync (booleanToken)

def diagnostic (ts : Tokens) : Option Tokens := do
  let (_,t) ← textToken (← take [.comma] ts)
  take [.rp,.semi] t

def actual : Tokens → Option (Value × Tokens)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "undefined",_⟩::t => some (.undefined,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.number n,_⟩::t => do guard (n ≤ 65535); pure (.index n,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.object,t)
  | _ => none

def functionBody (ts : Tokens) : Option (Value × Tokens) := do
  let t ← take [.word "function",.lp,.rp,.lc] ts
  match t with
  | ⟨.rc,_⟩::more => pure (.missing,more)
  | _ =>
    let t ← tight (← take [.word "return"] t)
    let (v,t) ← match take [.word "function",.lp,.rp,.lc,.rc] t with
      | some more => pure (Value.closure,more)
      | none => actual t
    pure (v,← take [.semi,.rc] t)

def group (callback : Bool) : Nat → Tokens → Option (List Value × Tokens)
  | 0,_ => none
  | n+1,ts => do
    match take [.word "asyncTest",.lp] ts with
    | none => pure ([],ts)
    | some t =>
      let (v,t) ← if callback then functionBody t else
        match t with
        | ⟨.rp,_⟩::_ => some (.missing,t)
        | _ => actual t
      let (vs,t) ← group callback n (← take [.rp,.semi] t)
      pure (v::vs,t)

def bools : Nat → Tokens → Option (List Bool × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (b,t) ← booleanToken ts
    match t with
    | ⟨.rb,_⟩::rest => pure ([b],rest)
    | ⟨.comma,_⟩::rest =>
      let (xs,t) ← bools n rest
      pure (b::xs,t)
    | _ => none

def listener : List Lexeme := [.word "function",.word "$DONE",.lp,.word "error",.rp,.lc]

def batch (ts : Tokens) : Option Program := do
  let t ← take ([.word "const",.word "doneValues",.eq,.lb,.rb,.semi] ++ listener) ts
  let ⟨.word ctor,_⟩::t ← take [.word "doneValues",.dot,.word "push",.lp,
    .word "error",.word "instanceof"] t | none
  guard (ctor = "Test262Error" ∨ ctor = "TypeError")
  let t ← take [.rp,.semi,.rc] t
  let callback := (take [.word "asyncTest",.lp,.word "function"] t).isSome
  let (args,t) ← group callback 9 t
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "doneValues",.comma,.lb] t
  let (expected,t) ← bools 8 t
  let [] ← take [.rp,.semi] t | none
  pure (.many ⟨ctor,callback,args,expected⟩)

def immediate (ts : Tokens) : Option Program := do
  let (msg,t) ← textToken (← take [.word "var",.word "called",.eq,.word "false",.semi,
    .word "var",.word "msg",.eq] ts)
  let t ← take (.semi::listener) t
  let t ← take [.word "called",.eq,.word "true",.semi,.word "assert",.lp,
    .word "error",.word "instanceof",.word "Test262Error",.rp,.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word "error",.dot,.word "message",.comma,.word "msg"] t
  let t ← tight (← take [.rc,.word "asyncTest",.lp,.word "function",.lp,.rp,.lc,
    .word "throw"] (← diagnostic t))
  let t ← take [.word "new",.word "Test262Error",.lp,.word "msg",.rp,.semi,.rc,
    .rp,.semi,.word "assert",.lp,.word "called"] t
  let [] ← diagnostic t | none
  pure (.immediate msg)

def missing (ts : Tokens) : Option Program := do
  let t ← tight (← take [.word "function",.word "makePromise",.lp,.rp,.lc,.word "return"] ts)
  let t ← tight (← take [.lc,.word "then",.lp,.word "res",.comma,.word "rej",.rp,.lc,.word "throw"] t)
  let (msg,t) ← textToken (← take [.word "new",.word "Error",.lp] t)
  let t ← take [.rp,.semi,.rc,.comma,.rc,.semi,.rc,.word "assert",.lp,.bang,.word "Object",.dot,
    .word "hasOwn",.lp,.word "globalThis",.comma,.str (ascii "$DONE"),.rp] t
  let [] ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "asyncTest",.lp,.word "makePromise",.rp,.semi,.rc,.rp,.semi]
      (← diagnostic t) | none
  pure (.missing msg)
end Decode

def parse : Tokens → Option Program
  | ts@(⟨.word "function",_⟩::_) => Decode.missing ts
  | ts@(⟨.word "var",_⟩::_) => Decode.immediate ts
  | ts@(⟨.word "const",_⟩::_) => Decode.batch ts
  | _ => none

end JsProof.Test262.AsyncSelf

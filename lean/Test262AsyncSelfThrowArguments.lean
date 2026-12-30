import Test262AsyncSelfThrowRun

/-!
Read calls and check the entire assertion and protected statements. The callback parser does not accept detached throw or return arguments. Only the final expression statement permits EOF insertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfThrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)

namespace Decode
abbrev Read := HarnessSelf.Read

def path : Read Path
  | ⟨.word "Test262Error",_⟩::t => some (.localName "Test262Error",t)
  | ts => HarnessSelf.path ts

def thrown (t : Tokens) : Option (Path × Tokens) := do
  let t ← tight (← take [.word "throw"] t)
  let (name,t) ← path (← take [.word "new"] t)
  pure (name,← take [.lp,.rp,.semi,.rc] t)

def plain : Read Body
  | ⟨.rc,_⟩::t => some (.ordinary .missing,t)
  | ts@(⟨.word "throw",_⟩::_) => do
    let (ctor,t) ← thrown ts
    pure (.synchronous ctor,t)
  | ts => do
    let t ← tight (← take [.word "return"] ts)
    match t with
    | ⟨.word "Promise",_⟩::u =>
      let (ctor,u) ← path (← take [.dot,.word "reject",.lp,.word "new"] u)
      pure (.native ctor,← take [.lp,.rp,.rp,.semi,.rc] u)
    | ⟨.lc,_⟩::⟨.word "then",_⟩::⟨.colon,_⟩::u =>
      match take [.word "function",.lp,.rp,.lc] u with
      | some u =>
        let (ctor,u) ← thrown u
        pure (.thenThrow ctor,← take [.comma,.rc,.semi,.rc] u)
      | none =>
        let (v,u) ← AsyncSelf.Decode.actual u
        pure (.field v,← take [.rc,.semi,.rc] u)
    | _ =>
      let (v,t) ← AsyncSelf.Decode.actual t
      pure (.ordinary v,← take [.semi,.rc] t)

def callback : Read Arg
  | ⟨.word "function",_⟩::ts => do
    let (body,t) ← plain (← take [.lp,.rp,.lc] ts)
    pure (.closure body,t)
  | ⟨.word "async",_⟩::ts => do
    let t ← take [.word "function",.lp,.rp,.lc] (← tight ts)
    let (body,t) ← HarnessSelf.callback t
    pure (.closure (.asyncFn body),t)
  | ⟨.word "Promise",_⟩::ts => do
    let t ← take [.dot,.word "resolve",.lp,.word "new",.word "Error",.lp] ts
    let (msg,t) ← textToken t
    pure (.promise msg,← take [.rp,.rp] t)
  | ts => do
    match take [.lc,.word "then",.colon,.word "function",.lp,.word "res",.comma,.word "rej",
        .rp,.lc,.word "res",.lp,.word "true",.rp,.semi,.rc,.comma,.rc] ts with
    | some t => pure (.thenable,t)
    | none =>
      let (x,t) ← AsyncSelf.Decode.actual ts
      pure (.nonFunction x,t)

def arguments : Read Request
  | ⟨.rp,_⟩::⟨.semi,_⟩::t => some (.absent,t)
  | ⟨.word "function",_⟩::t => do
    pure (.single,← take [.lp,.rp,.lc,.rc,.rp,.semi] t)
  | ts => do
    let (ctor,t) ← path ts
    let (arg,t) ← callback (← take [.comma] t)
    let (message,t) ← match t with
      | ⟨.comma,_⟩::u => do
        let (msg,u) ← textToken u
        pure (some msg,u)
      | _ => pure (none,t)
    pure (.pair ctor arg message,← take [.rp,.semi] t)

def helper : List Lexeme := [.word "assert",.dot,.word "throwsAsync",.lp]
def done : List Lexeme := [.word "assert",.lp,.word "p",.word "instanceof",.word "Promise"]
def awaited : List Lexeme := [.word "await",.word "p",.semi]
def mark : List Lexeme := [.word "caught",.eq,.word "false",.semi]

def tryBlock (check : Bool) (ts : Tokens) : Option Tokens := do
  let ex := if check then "e" else "err"
  let t ← take ([.word "try",.lc] ++ awaited ++ [.rc,.word "catch",.lp,.word ex,.rp,.lc,
    .word "caught",.eq,.word "true",.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word ex,.dot,.word "constructor",.comma,.word "Test262Error",.comma]) ts
  let (_,t) ← textToken t
  let t ← if check then pure t else do
    let t ← take [.plus,.word "err",.dot,.word "constructor",.dot,.word "name",.plus] t
    let (_,t) ← textToken t
    pure t
  let t ← take [.rp,.semi,.rc,.word "finally",.lc,.word "assert",.lp,.word "caught",.comma] t
  let (_,t) ← textToken t
  let t ← if check then take [.plus,.word "func"] t else pure t
  take [.rp,.semi,.rc] t

def test (ts : Tokens) : Option Tokens := do
  let t ← take [.word "asyncTest",.lp,.word "async"] ts
  take [.word "function",.lp,.rp,.lc] (← tight t)

def endTest : Tokens → Option Unit
  | [⟨.rc,_⟩,⟨.rp,_⟩] | [⟨.rc,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] => some ()
  | _ => none

end Decode

end JsProof.Test262.AsyncSelfThrow

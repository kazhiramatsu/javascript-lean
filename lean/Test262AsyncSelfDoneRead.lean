import Test262AsyncSelfDoneRun

/-!
Read the replacements, argument expressions, comparisons and all reaction bodies. Require explicit semicolons and no LineTerminator in restricted productions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfDone
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)

open AsyncFromSync (booleanToken)
namespace Decode

def saved : List Lexeme := [.word "var",.word "realDone",.eq,.word "$DONE",.semi]
def counter : List Lexeme := [.word "var",.word "doneCalls",.eq,.number 0,.semi]
def listener : List Lexeme :=
  [.word "globalThis",.dot,.word "$DONE",.eq,.word "function",.lp]
def check : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def increment (ts : Tokens) : Option Tokens := do
  take [.increment,.semi] (← tight (← take [.word "doneCalls"] ts))

def setup : Tokens → Option (Handler × Tokens)
  | ts@(⟨.word "const",_⟩::_) => do
    let t ← take [.word "const",.word "rejectionValues",.eq,.lb,.rb,.semi] ts
    let t ← take (saved ++ listener) t
    let t ← take [.word "mustBeDefined",.rp,.lc,.word "rejectionValues",.dot,.word "push",
      .lp,.word "mustBeDefined",.rp,.semi,.rc,.semi,.word "const",.word "someObject",
      .eq,.lc,.rc,.semi] t
    pure (.record,t)
  | ts@(⟨.word "var",_⟩::⟨.word "realDone",_⟩::_) => do
    let t ← increment (← take (saved ++ counter ++ listener ++ [.rp,.lc]) ts)
    pure (.count,← take [.rc,.semi] t)
  | ts => do
    let t ← increment (← take (counter ++ saved ++ listener ++ [.word "noError",.rp,.lc]) ts)
    let t ← take (check ++ [.word "noError",.comma,.word "undefined"]) t
    pure (.discard,← take [.rc,.semi] (← AsyncSelf.Decode.diagnostic t))

def expr : Tokens → Option (Expression × Tokens)
  | ⟨.word "someObject",_⟩::t => some (.shared,t)
  | ⟨.word "new",_⟩::t => do
    let (msg,t) ← textToken (← take [.word "Test262Error",.lp] t)
    pure (.error msg,← take [.rp] t)
  | ts => do
    match booleanToken ts with
    | some (b,t) => pure (.bool b,t)
    | none =>
      let (v,t) ← AsyncSelf.Decode.actual ts
      pure (.literal v,t)

def method (yes no : String) : Tokens → Option (Bool × Tokens)
  | ⟨.word name,_⟩::t =>
    if name = yes then some (true,t) else if name = no then some (false,t) else none
  | _ => none

def returned : Tokens → Option (Invocation × Tokens)
  | ⟨.word "Promise",_⟩::t => do
    let (reject,t) ← method "reject" "resolve" (← take [.dot] t)
    let (arg,t) ← expr (← take [.lp] t)
    pure (.native reject arg,← take [.rp] t)
  | ⟨.lc,_⟩::t => do
    let t ← take [.word "then",.lp,.word "res",.comma,.word "rej",.rp,.lc] t
    let (reject,t) ← method "rej" "res" t
    let (b,t) ← booleanToken (← take [.lp] t)
    pure (.direct reject b,← take [.rp,.semi,.rc,.comma,.rc] t)
  | ⟨.str s,_⟩::t => some (.incorrect s,t)
  | _ => none

def call (test : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let t ← take [.word "asyncTest",.lp] ts
  let (f,t) ← match take [.lc,.rc] t with
    | some u => pure (Invocation.notCallable,u)
    | none => do
      let t ← tight (← take [.word "function",.lp,.rp,.lc,.word "return"] t)
      let (f,t) ← returned t
      pure (f,← take [.semi,.rc] t)
  let t ← take (if test then [.rp,.rp,.semi] else [.rp,.semi]) t
  pure (.invoke test f,t)

def elements : Nat → Tokens → Option (List Expression × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← expr ts
    match t with
    | ⟨.comma,_⟩::u =>
      let (xs,v) ← elements n u
      pure (x::xs,v)
    | _ => pure ([x],← take [.rb,.rp,.semi] t)

def statement : Tokens → Option (Statement × Tokens)
  | ts@(⟨.word "asyncTest",_⟩::_) => call false ts
  | ts => do
    match take check ts with
    | some (⟨.word "undefined",_⟩::t) => call true (← take [.comma] t)
    | some (⟨.word "doneCalls",_⟩::t) =>
      let (n,t) ← numberToken (← take [.comma] t)
      guard (n ≤ 65535)
      pure (.expect n,← AsyncSelf.Decode.diagnostic t)
    | _ =>
      let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "rejectionValues",.comma,.lb] ts
      let (xs,t) ← elements 10 t
      pure (.array xs,t)

def statements : Nat → Tokens → Option (List Statement × Tokens)
  | 0,_ => none
  | _+1,⟨.rc,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (x,t) ← statement ts
    let (xs,t) ← statements n t
    pure (x::xs,t)

def callbacks : Nat → Tokens → Option (List (List Statement))
  | 0,_ => none
  | n+1,ts => do
    let t ← take [.dot,.word "then",.lp] ts
    match take [.word "realDone",.comma,.word "realDone",.rp,.semi] t with
    | some [] => pure []
    | _ =>
      let t ← tight (← take [.lp,.rp] t)
      let (body,t) ← statements 10 (← take [.arrow,.lc] t)
      let rest ← callbacks n (← take [.rp] t)
      pure (body::rest)

end Decode

def parse (ts : Tokens) : Option Program := do
  let (h,t) ← Decode.setup ts
  let t ← tight (← take [.lp,.word "async"] t)
  let (body,t) ← Decode.statements 10 (← take [.word "function",.lp,.rp,.lc] t)
  let chain ← Decode.callbacks 10 (← take [.rp,.lp,.rp] t)
  pure ⟨h,body,chain⟩

end JsProof.Test262.AsyncSelfDone

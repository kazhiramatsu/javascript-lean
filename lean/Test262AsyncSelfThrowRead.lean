import Test262AsyncSelfThrowArguments

/-!
A reassignment requires an initial var. Each catch must observe false before await, either by declaration or a reset. Extra assertions, calls, arguments, or tokens are rejected.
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

def checked : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | n+1,ts => do
    match endTest ts with
    | some () => pure []
    | none =>
      let t ← take [.word "await",.word "checkRejects",.lp] ts
      let (arg,t) ← match t with
        | ⟨.rp,_⟩::_ => pure (Arg.nonFunction .missing,t)
        | _ => callback t
      let rest ← checked n (← take [.rp,.semi] t)
      pure (⟨.pair (.localName "Test262Error") arg none,.helper⟩::rest)

def helperBody (ts : Tokens) : Option Program := do
  let t ← tight (← take [.word "async"] ts)
  let t ← take ([.word "function",.word "checkRejects",.lp,.word "func",.rp,.lc,.word "var"]
    ++ mark ++ [.word "const",.word "p",.eq] ++ helper ++ [.word "Test262Error",.comma,
    .word "func",.rp,.semi] ++ done) t
  let t ← tryBlock true (← AsyncSelf.Decode.diagnostic t)
  let t ← test (← take [.rc] t)
  pure ⟨.check,← checked 24 t⟩

def sequence (bound catchable used : Bool) : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | n+1,ts => do
    match endTest ts with
    | some () => pure []
    | none =>
      let t ← if used then take mark ts else pure ts
      let (more,t) ← if bound then pure (true,t) else
        match t with
        | ⟨.word "var",_⟩::u => pure (true,u)
        | ⟨.word "const",_⟩::u => pure (false,u)
        | _ => none
      let (request,t) ← arguments (← take ([.word "p",.eq] ++ helper) t)
      let t ← take (done ++ [.rp,.semi]) t
      let (how,t) ← match take awaited t with
        | some u => pure (Check.success,u)
        | none => do
          guard catchable
          pure (.caught,← tryBlock false t)
      let rest ← if more then sequence true catchable (how = .caught) n t else do
        endTest t
        pure []
      pure (⟨request,how⟩::rest)

def capture : List Lexeme :=
  [.word "var",.word "intrinsicTypeError",.eq,.word "TypeError",.semi]

def plainTest (ts : Tokens) : Option Program := do
  let t ← test ts
  match take capture t with
  | some u =>
    let u ← take ([.word "var"] ++ mark ++ [.word "var",.word "realmGlobal",.eq,.word "$262",
      .dot,.word "createRealm",.lp,.rp,.dot,.word "global",.semi]) u
    pure ⟨.realm,← sequence false true false 16 u⟩
  | none =>
    match take ([.word "var"] ++ mark) t with
    | some u => pure ⟨.plain,← sequence false true false 16 u⟩
    | none => pure ⟨.plain,← sequence false false false 16 t⟩

end Decode

def parse : Tokens → Option Program
  | ts@(⟨.word "async",_⟩::_) => Decode.helperBody ts
  | ts@(⟨.word "var",_⟩::_) => do
    let t ← Decode.test (← take Decode.capture ts)
    let t ← take ([.word "function",.word "TypeError",.lp,.rp,.lc,.rc,.word "var"]
      ++ Decode.mark) t
    pure ⟨.shadow,← Decode.sequence false true false 16 t⟩
  | ⟨.word "function",_⟩::ts => do
    let t ← Decode.test (← take [.word "MyError",.lp,.rp,.lc,.rc] ts)
    pure ⟨.custom,← Decode.sequence false false false 16 t⟩
  | ts => Decode.plainTest ts

end JsProof.Test262.AsyncSelfThrow

import Test262ArgumentIsolationTokens

/-! Parse every nested declaration, including the bodies never called. Empty try and fully delimited catch are distinguished from a throwing body. A call is recorded only for an explicit matching invocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

def endCall := [Lexeme.lp,.rp,.semi]

def readPWrite (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::⟨.semi,_⟩::t ← take [.word "p",.eq] ts | none
  return (n,t)

def readLocalFunction (ts : Tokens) : Option (Nested × Tokens) := do
  let t ← take [.word "function",.word "p",.lp,.rp,.lc] ts
  if let ⟨.rc,_⟩::t := t then
    let (n,t) ← readPWrite t
    return (.declaration false n,t)
  let (n,t) ← readPWrite t
  return (.declaration true n,← take ([.rc,.word "p"] ++ endCall) t)

def closureText (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "innermost",.lp,.rp,.lc,.word "p",.eq,
    .number 1776,.semi,.word "return"] ts
  take [.number 12,.semi,.rc] (← tight t)

def innerBody (code shadow : Bool) (ts : Tokens) : Option (Nested × Tokens) := do
  if code then
    return (.eval shadow,← take [.word "eval",.lp,.word "code",.rp,.semi] ts)
  if let some (n,t) := readPWrite ts then return (.set shadow n,t)
  guard (!shadow)
  if let ⟨.word "var",_⟩::t := ts then
    let t ← take [.word "p",.eq,.number 12,.semi] t
    let t ← take [.word "return"] (← closureText t)
    return (.dormantVar,← take ([.word "innermost"] ++ endCall) (← tight t))
  if let ⟨.word "try",_⟩::t := ts then
    let t ← take [.lc,.rc,.word "catch",.lp,.word "p",.rp,.lc,.word "var",.word "f",.eq] t
    let t ← take [.semi,.word "f",.lp,.rp,.semi,.rc] (← closureText t)
    return (.catchOnly,t)
  readLocalFunction ts

def readInner (sig : Signature) (ts : Tokens) : Option (Action × Tokens) := do
  guard (sig.strict && (sig.formals == ["p"] || sig.formals == ["code","p"]))
  let ts ← take [.word "function",.word "inner",.lp] ts
  let (shadow,t) := match ts with
    | ⟨.word "p",_⟩::rest => (true,rest)
    | _ => (false,ts)
  let (f,t) ← innerBody (sig.formals == ["code","p"]) shadow (← take [.rp,.lc] t)
  let t ← take [.rc] t
  let active := take ([.word "inner"] ++ endCall) t
  if let .dormantVar := f then guard active.isNone
  let t ← take [.word "return"] (active.getD t)
  return (.inner f active.isSome,← take [.word "arguments",.semi,.rc] (← tight t))

end JsProof.Test262.ArgumentIsolation

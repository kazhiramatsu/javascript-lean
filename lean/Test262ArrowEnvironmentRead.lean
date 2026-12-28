import Test262ArrowEnvironmentRun

/-!
The lexer preserves line breaks in comments. Arrow and return use
restricted productions. Arguments to eval are source strings, checked in
the interpreter by the same token scanner, with no interpolation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowEnvironment
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn hidden)
open EvalScopes (State Record Chain Memory Store variableSlot initial globalThis withScope
  withObject evaluator global context lookupValue lookupValue_iff Resolved)
open Objects.Compound
open EvalResult (Engine Site perform)

abbrev lex := AsyncFromSync.lexAll

namespace Read
open ArrowBindings.Read (assertion)
open ArrowCapture.Read (under declaration)
open ArrowShape.Read (arrow)
open AsyncFromSync (start)

def call : Reader Text := fun ts => do
  let (s,t) ← textToken (← take [.word "eval",.lp] ts)
  pure (s,← take [.rp] t)

def zero : Tokens → Option Tokens := fun ts => do arrow (← take [.lp,.rp] ts)
def message (ts : Tokens) := do
  let (_,t) ← textToken (← take [.comma] ts)
  take [.rp,.semi] t

def twice (t : Tokens) := take [.word "foo",.lp,.rp,.lp,.rp,.comma] t

def returned : Reader Program := fun ts => do
  let (s,t) ← call (← start "return" (← declaration "foo" ts))
  let t ← twice (← assertion (← take [.semi,.rc] t))
  pure (.returned s,← message (← take [.word "this"] t))

def nested : Reader Program := fun ts => do
  let t ← zero (← start "return" (← declaration "foo" ts))
  let (inner,t) ← call t
  let (outer,t) ← call (← assertion (← take [.semi,.rc] t))
  pure (.nested inner outer,← message (← take [.comma,.word "this"] t))

def assigned : Reader Program := fun ts => do
  let t ← declaration "foo" (← take [.word "var",.word "a",.semi] ts)
  let (s,t) ← call t
  let .body false (.assign n) ← decode s | none
  let t ← zero (← start "return" (← take [.semi] t))
  let t ← twice (← assertion (← take [.word "a",.semi,.rc] t))
  let (e,t) ← numberToken t
  pure (.assigned s n e,← message t)

def shadowed : Reader Program := fun ts => do
  let t ← take [.word "var",.word "a",.eq,.lc,.word "a",.colon] (← declaration "foo" ts)
  let (n,t) ← numberToken t
  let t ← take [.rc,.semi,.word "with",.lp,.word "a",.rp,.lc] t
  let t ← zero (← start "return" t)
  let t ← twice (← assertion (← take [.word "a",.semi,.rc,.rc] t))
  let (e,t) ← numberToken t
  pure (.shadowed n e,← message t)

def af : Reader Nat := fun ts => do
  let t ← under (← take [.word "var",.word "af",.eq] ts)
  let (n,t) ← numberToken (← take [.lc,.word "foo",.eq] t)
  pure (n,← take [.semi,.rc,.semi,.word "af",.lp,.rp,.semi] t)

def implicit : Reader Program := fun ts => do
  let (n,t) ← af ts
  let (e,t) ← numberToken (← take [.word "foo",.comma] (← assertion t))
  pure (.implicit n e,← take [.rp,.semi] t)

def forbidden : Reader Program := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (n,t) ← af t
  let t ← assertion (← take [.rc,.rp,.semi] t)
  let (e,t) ← textToken (← take [.word "typeof",.word "foo",.comma] t)
  pure (.forbidden n e,← take [.rp,.semi] t)

def delayed : Reader Program := fun ts => do
  let (n,t) ← numberToken (← take [.word "var",.word "yield",.eq] ts)
  let t ← take [.semi,.word "var",.word "f",.comma,.word "paramValue",.semi,
    .word "f",.eq,.lp,.word "x",.eq,.word "yield",.rp] t
  let t ← take [.lc,.word "paramValue",.eq,.word "x",.semi,.rc,.semi,
    .word "f",.lp,.rp,.semi] (← arrow t)
  let (e,t) ← numberToken (← take [.word "paramValue",.comma] (← assertion t))
  pure (.delayed n e,← take [.rp,.semi] t)
end Read

def grammar : Reader Program := fun t =>
  Read.returned t <|> Read.nested t <|> Read.assigned t <|> Read.shadowed t <|>
  Read.implicit t <|> Read.forbidden t <|> Read.delayed t

end JsProof.Test262.ArrowEnvironment

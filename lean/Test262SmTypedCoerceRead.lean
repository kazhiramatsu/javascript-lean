import Test262SmTypedBuffer
import Test262SmMethodLiteralGenerate
import Test262SmStrictRebindRead
import Test262TypedArrayWriteDefine
import ObjectToDescriptor

/-!
Recognize three closed function bodies with local counters, a method closure and distinct Reflect calls. Check restricted newlines on post-increment and return. Preserve the inner and outer limits and every assertion operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCoerce
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)


open Values (Number)
open SmClassMembers (same endCheck)
open SmStrictRebind (less)
open SmTargetCall (Rounds)
open TypedArrayWrite (Layout State)

abbrev lex := SmStrictRebind.lex
abbrev piece := SmStrictRebind.piece
abbrev scheme := SmStrictRebind.scheme

inductive Method
  | plain
  | reflect (expected : Bool)
  | define (expected : Bool)
  deriving Lean.ToExpr

structure Row where
  method : Method
  size : Nat
  claim : Option Nat
  repeats : Nat
  deriving Lean.ToExpr

structure Program where
  ordinary : Row
  reflect : Row
  define : Row
  deriving Lean.ToExpr

def descriptor (t : Tokens) := take
  [.word "var",.word "desc",.eq,.lc,.word "value",.comma,.word "writable",.colon,.word "true",
    .comma,.word "enumerable",.colon,.word "true",.comma,.word "configurable",.colon,.word "true",
    .rc,.semi] t

def hook (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,.word "var",.word "value",.eq,
    .lc,.word "valueOf",.lp,.rp,.lc,.word "callCount"] t
  let t ← take [.increment,.semi,.word "return"] (← tight t)
  take [.number 1,.semi,.rc,.rc,.semi] (← tight t)

def startLoop (t : Tokens) := take
  [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",less] t

def increment (t : Tokens) := take [.semi,.increment,.word "i",.rp] t

def body (name : String) (t : Tokens) : Option (Method × Tokens) := do
  if name = "plainSet" then
    let t ← take [.word "ta",.lb,.number 0,.rb,.eq,.word "value"] t
    return (.plain,← finish t)
  let define := name == "defineProp"
  let t ← take [.word "Reflect",.dot,.word (if define then "defineProperty" else "set"),.lp,
    .word "ta",.comma,.number 0,.comma,.word (if define then "desc" else "value"),
    .rp,.comma] (← same t)
  let (expected,t) ← booleanToken t
  pure (if define then .define expected else .reflect expected,← endCheck t)

def expected (t : Tokens) : Option (Option Nat × Tokens) := do
  if let some t := take [.word "N"] t then return (none,t)
  let (n,t) ← number t
  pure (some n,t)

def row (name : String) (t : Tokens) : Option (Row × Tokens) := do
  let t ← hook (← take [.word "function",.word name,.lp,.rp,.lc] t)
  let t ← if name = "defineProp" then descriptor t else pure t
  let (n,t) ← number (← take [.word "var",.word "N",.eq] t)
  let t ← take [.semi,.word "var",.word "ta",.eq,.word "new",.word "Int32Array",.lp,
    .number 0,.rp,.semi] t
  let t ← increment (← take [.word "N"] (← startLoop t))
  let (m,t) ← body name t
  let (c,t) ← expected (← take [.word "callCount",.comma] (← same t))
  let t ← startLoop (← take [.rc] (← endCheck t))
  let (k,t) ← number t
  pure (⟨m,n,c,k⟩,← finish (← take [.word name,.lp,.rp] (← increment t)))

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← row "plainSet" ts
  let (b,t) ← row "reflectSet" t
  let (c,[]) ← row "defineProp" t | none
  pure ⟨a,b,c⟩

end JsProof.Test262.SmTypedCoerce

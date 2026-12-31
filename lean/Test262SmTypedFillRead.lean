import Test262SmTypedFillGate

/-!
The early helper receives ta.buffer before the fill call. The late helper receives ta and reads its buffer from valueOf. Keep the two source arrays and numeric arguments independent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFill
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

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrays.Ranges (Ops)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedHook (Timing ops start last value)
open TryCatch (World)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Batch where
  lengths : List Nat
  argument : Nat
  deriving Lean.ToExpr

structure Program where
  early : Batch
  late : Batch
  deriving Lean.ToExpr

def name : Timing → String
  | .early => "DetachArrayBufferValue"
  | .late => "DetachTypedArrayValue"

def method (d : Timing) (ts : Tokens) : Option Tokens := do
  let slot := match d with | .early => "buffer" | .late => "ta"
  let t ← take [.word "function",.word (name d),.lp,.word slot,.comma,.word "value",.rp,
    .lc,.word "return"] ts
  let t ← take [.lc,.word "valueOf",.lp,.rp,.lc,.word "$DETACHBUFFER",.lp,.word slot] (← tight t)
  let t ← match d with
    | .early => some t
    | .late => take [.dot,.word "buffer"] t
  let t ← take [.rp,.semi,.word "return"] t
  take [.word "value",.semi,.rc,.rc,.semi,.rc] (← tight t)

def batch (d : Timing) (ts : Tokens) : Option (Batch × Tokens) := do
  let t ← take [.word "for",.lp,.word "let",.word "length",.word "of",.lb] ts
  let (ns,t) ← SmTypedDetach.items 12 t
  let t ← take [.rp,.lc,.word "let",.word "ta",.eq,.word "new",.word "Int32Array",
    .lp,.word "length",.rp,.semi,.word "let",.word "value",.eq,.word (name d),.lp,.word "ta"] t
  let t ← match d with
    | .early => take [.dot,.word "buffer"] t
    | .late => some t
  let (v,t) ← number (← take [.comma] t)
  let t ← throws "TypeError" (← take [.rp,.semi] t)
  let t ← take [.word "ta",.dot,.word "fill",.lp,.word "value",.rp,.rp,.semi,.rc] t
  pure (⟨ns,v⟩,t)

def parse (ts : Tokens) : Option Program := do
  let t ← method .late (← method .early ts)
  let (a,t) ← batch .early t
  let (b,[]) ← batch .late t | none
  pure ⟨a,b⟩

end JsProof.Test262.SmTypedFill

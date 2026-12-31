import Test262SmTypedFillGate
import Test262SmTypedBufferRun
import Test262TypedArrayDetachInvoke

/-!
Read the entire dormant poison function, including throw and return line restrictions. Calling the initializer, changing a callback identity or adding an unparsed operation invalidates the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoison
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
open TypedArrayStates (Layout callbackId)
open TypedArrayBrands (Entry)
open TryCatch (World)


abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Body where
  before : Text
  after : Text
  deriving Lean.ToExpr

inductive Arguments where
  | empty | one | twice
  deriving Lean.ToExpr

structure Probe where
  name : String
  args : Arguments
  deriving Lean.ToExpr

inductive Program where
  | fromTyped (length : Nat)
  | sequence (bytes : Nat) (code : Body) (checks : List Probe)
  deriving Lean.ToExpr

def poison (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.word "var",.word "POISON",.eq,.lp,.word "function",.lp,.rp,.lc,
    .word "var",.word "internalTarget",.eq,.lc,.rc,.semi,
    .word "var",.word "throwForAllTraps",.eq,.word "new",.word "Proxy",.lp,
    .word "internalTarget",.comma,.lc,.word "get",.lp,.word "target",.comma,
    .word "prop",.comma,.word "receiver",.rp,.lc] ts
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "target",.comma,
    .word "internalTarget",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "receiver",.comma,.word "throwForAllTraps",.rp,.semi,.word "throw"] t
  let (a,t) ← textToken (← tight t)
  let (b,t) ← textToken (← take [.plus,.word "prop",.plus] t)
  let t ← take [.semi,.rc,.rc,.rp,.semi,.word "return"] t
  let t ← take [.word "new",.word "Proxy",.lp,.word "throwForAllTraps",.comma,
    .word "throwForAllTraps",.rp,.semi,.rc,.rp,.semi] (← tight t)
  pure (⟨a,b⟩,t)

def arguments : Tokens → Option (Arguments × Tokens)
  | ⟨.rp,_⟩::t => some (.empty,t)
  | ⟨.word "POISON",_⟩::⟨.rp,_⟩::t => some (.one,t)
  | ⟨.word "POISON",_⟩::⟨.comma,_⟩::⟨.word "POISON",_⟩::⟨.rp,_⟩::t => some (.twice,t)
  | _ => none

def checks : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let ⟨.word name,_⟩::⟨.lp,_⟩::t ← take [.lc,.word "array",.dot] (← throws "TypeError" ts)
      | none
    let (args,t) ← arguments t
    let rest ← checks fuel (← take [.semi,.rc,.rp,.semi] t)
    pure (⟨name,args⟩::rest)

def parse : Tokens → Option Program
  | ⟨.word "var",_⟩::t => do
    let (n,t) ← number (← take [.word "ta",.eq,.word "new",.word "Int32Array",.lp] t)
    let t ← take [.rp,.semi,.word "$DETACHBUFFER",.lp,.word "ta",.dot,.word "buffer",.rp,.semi] t
    let [] ← take [.word "Int32Array",.dot,.word "from",.lp,.word "ta",.rp,.rp,.semi]
      (← throws "TypeError" t) | none
    pure (.fromTyped n)
  | t => do
    let (b,t) ← number (← take [.word "let",.word "buffer",.eq,.word "new",.word "ArrayBuffer",.lp] t)
    let t ← take [.rp,.semi,.word "let",.word "array",.eq,.word "new",.word "Int32Array",.lp,
      .word "buffer",.rp,.semi,.word "$DETACHBUFFER",.lp,.word "buffer",.rp,.semi] t
    let (body,t) ← poison t
    let p::ps ← checks 36 t | none
    pure (.sequence b body (p::ps))

end JsProof.Test262.SmTypedPoison

import Test262SmTypedShellTrace

/-!
Sloppy and strict Script modes share this grammar. Parse every assertion and its formal parameters in order, including the line restriction before the arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShell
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
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)


abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

inductive Program where
  | call (argument : Nat)
  | descriptor (configurable enumerable writable : Bool) (arity : Nat)
  deriving Lean.ToExpr

def start := take [.word "for",.lp,.word "var",.word "constructor",.word "of",
  .word "anyTypedArrayConstructors",.rp,.lc]

def calls (t : Tokens) : Option Program := do
  let t ← take [.word "constructor",.lp,.rp,.rp,.semi] (← throws "TypeError" t)
  let (arg,t) ← number (← take [.word "constructor",.lp] (← throws "TypeError" t))
  let t ← take [.rp,.rp,.semi] t
  let t ← take [.word "constructor",.dot,.word "call",.lp,.word "null",.rp,.rp,.semi]
    (← throws "TypeError" t)
  let t ← take [.word "constructor",.dot,.word "apply",.lp,.word "null",.comma,
    .lb,.rb,.rp,.rp,.semi] (← throws "TypeError" t)
  let [] ← take [.word "Reflect",.dot,.word "apply",.lp,.word "constructor",.comma,
    .word "null",.comma,.lb,.rb,.rp,.rp,.semi,.rc] (← throws "TypeError" t) | none
  pure (.call arg)

def sameValue := take [.word "assert",.dot,.word "sameValue",.lp]

def expect (field : String) (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← booleanToken (← take [.word "desc",.dot,.word field,.comma]
    (← sameValue t))
  pure (b,← take [.rp,.semi] t)

def descriptor (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "desc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "constructor",.dot,.word "__proto__",.comma] t
  let (name,t) ← textToken t
  guard (name = ascii "from")
  let (c,t) ← expect "configurable" (← take [.rp,.semi] t)
  let (e,t) ← expect "enumerable" t
  let (w,t) ← expect "writable" t
  let (n,t) ← number (← take [.word "constructor",.dot,.word "from",.dot,.word "length",.comma]
    (← sameValue t))
  let [] ← take [.word "new",.word "constructor",.dot,.word "from",.lp,.rp,.rp,.semi,.rc]
    (← throws "TypeError" (← take [.rp,.semi] t)) | none
  pure (.descriptor c e w n)

def parse (ts : Tokens) : Option Program := do
  let t ← start ts
  match t with
  | ⟨.word "var",_⟩::_ => descriptor t
  | _ => calls t

end JsProof.Test262.SmTypedShell

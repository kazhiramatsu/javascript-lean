import Test262TypedImmutableGateSyntax

/-!
Two getters and the returned constructor close over the same
immutable backing store. Parse each side effect in source order,
including the logging statement before the constructor returns.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedImmutableGate.lexAll

inductive Method where
  | filter | map | slice
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  op : Method
  input : Column
  output : Column
  events : Column
  deriving Repr, Lean.ToExpr

namespace Read
open TypedImmutableGate.Read (construct dense)

def push (s : String) (t : Tokens) : Option Tokens :=
  take [.word "calls",.dot,.word "push",.lp,.str (ascii s),.rp,.semi] t

def target : Reader Column := fun t => do
  let t ← take [.lp,.word "new",.word "TA",.lp] (← take (binding "iab") t)
  let (ys,t) ← dense t
  let t ← take [.rp,.rp,.dot,.word "buffer",.dot,.word "transferToImmutable",.lp,.rp,.semi] t
  return (ys,t)

def getter := take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc]
def release := take [.rc,.rc,.rp,.semi]

def holder (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.rc,.semi] (← take (binding "constructor") t)
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "ta",.comma,
    .str (ascii "constructor")] t
  let t ← push "get ta.constructor" (← getter t)
  release (← take [.word "return",.word "constructor",.semi] t)

def species (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "constructor",.comma,
    .word "Symbol",.dot,.word "species"] t
  let t ← push "get ta.constructor[Symbol.species]" (← getter t)
  let t ← take [.word "return",.word "function",.word "speciesCtor",.lp,.rp,.lc] t
  let t ← take (binding "result") (← push "construct result" t)
  let t ← take [.word "new",.word "TA",.lp,.word "iab",.rp,.semi] t
  let t ← push "return result" t
  release (← take [.word "return",.word "result",.semi,.rc,.semi] t)

def prepare : Reader (Column × Column) := fun t => do
  let t ← take [.word "var",.word "calls",.eq,.lb,.rb,.semi] t
  let (xs,t) ← construct (← take (binding "ta") t)
  let (ys,t) ← target t
  return ((xs,ys),← species (← holder t))

end Read
end JsProof.Test262.TypedImmutableSpecies

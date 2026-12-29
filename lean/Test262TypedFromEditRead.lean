import Test262TypedStaticEditStore
import Test262TypedStaticGateRealm
import Test262ObjectBoxNumbers
import ObjectTypedTransferLaws

/-!
Explicit JS constructor returning a saved Int8Array. The actual
argument of from.call may be a separate plain array, a separate typed
array constructed from it, or the destination itself after a set.
Only the scalar-triggered detach and resize effects are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity Witness)
open TypedStaticEdit (Image Painted Edited)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open Iteration
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (iteratorKey ordinary symbol)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

inductive Source where
  | array | typed | same
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  start : Nat
  maximum : Option Nat
  src : Source
  values : List Nat
  trigger : Nat
  delta : Nat
  change : Option Nat
  length : Nat
  first : Option Nat
  deriving Repr, Lean.ToExpr

namespace Read

def entries : Nat → List Nat → Reader (List Nat)
  | 0,_,_ => none
  | fuel+1,acc,t => do
    let (v,t) ← nat t
    if let some t := take [.comma] t then return ← entries fuel (v::acc) t
    return ((v::acc).reverse,← take [.rb] t)

def source : Reader (Source × List Nat) := fun t => do
  if let some t := take [.word "target",.dot,.word "set",.lp,.lb] t then
    let (xs,t) ← entries 5 [] t
    return ((.same,xs),← take [.rp,.semi] t)
  let t ← take [.word "let",.word "values",.eq] t
  if let some t := take [.word "new",.word "Int8Array",.lp,.lb] t then
    let (xs,t) ← entries 5 [] t
    return ((.typed,xs),← take [.rp,.semi] t)
  let (xs,t) ← entries 5 [] (← take [.lb] t)
  return ((.array,xs),← take [.semi] t)

def assignment (x : String) : Parts := [.word "let",.word x,.eq]
def preamble : Reader (Nat × Option Nat) := fun t => do
  let (x,t) ← word (← take [.word "let"] t)
  let (n,t) ← nat (← take [.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let (m,t) ← match x with
    | "ab" => some (none,t)
    | "rab" => do
      let (k,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
      pure (some k,← take [.rc] t)
    | _ => none
  return ((n,m),← take ([.rp,.semi] ++ assignment "target" ++
    [.word "new",.word "Int8Array",.lp,.word x,.rp,.semi]) t)

def invoke (src : Source) : Parts := assignment "result" ++
  [.word "Int32Array",.dot,.word "from",.dot,.word "call",.lp,.word "function",
    .lp,.rp,.lc,.word "return",.word "target",.semi,.rc,.comma,
    .word (if src = .same then "target" else "values"),.comma,.word "v"]

def effect (max : Option Nat) : Reader (Option Nat) := fun t => do
  if max.isSome then
    let (k,t) ← nat (← take [.word "rab",.dot,.word "resize",.lp] t)
    return (some k,← take [.rp,.semi] t)
  return (none,← take [.word "$DETACHBUFFER",.lp,.word "ab",.rp,.semi] t)

def same : Parts := [.word "assert",.dot,.word "sameValue",.lp,.word "result"]

def final : Reader (Option Nat) := fun t => do
  if t.isEmpty then return (none,t)
  let (v,t) ← nat (← take (same ++ [.lb,.decimal 0,.rb,.comma]) t)
  return (some v,← take [.rp,.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let ((n,m),t) ← Read.preamble t
  let ((src,xs),t) ← Read.source t
  let ⟨.word "=>",_,false⟩ :: t ← take (Read.invoke src) t | none
  let ⟨.equal true false,_,_⟩ :: t ← take [.lc,.word "if",.lp,.word "v"] t | none
  let (k,t) ← nat t
  let (a,t) ← Read.effect m (← take [.rp,.lc] t)
  let (inc,t) ← nat (← take [.rc,.word "return",.word "v",.plus] t)
  let t ← take ([.semi,.rc,.rp,.semi] ++ Read.same ++ [.comma,.word "target",.rp,.semi]) t
  let (len,t) ← nat (← take (Read.same ++ [.dot,.word "length",.comma]) t)
  let (first,[]) ← Read.final (← take [.rp,.semi] t) | none
  return ⟨n,m,src,xs,k,inc,a,len,first⟩
end JsProof.Test262.TypedFromEdit

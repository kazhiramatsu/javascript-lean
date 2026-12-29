import Test262TypedRABStableSyntax

/-!
Direct predicate calls and fresh collectors on the receiver. The
assert.throws operation accepts exactly one call to the selected method.
It cannot succeed by swallowing an independent exception in its body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Expected Handler)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)
def lexAll := IteratorStable.lexAll

namespace Read

def wrapper (method varName : String) (fold reverse : Bool) : Parts :=
  [.word "const",.word varName,.eq,.lb,.rb,.semi,.word "array",.dot,.word method,.lp] ++
  (if fold then [.lp,.word "acc",.comma,.word "n",.rp] else [.word "n"]) ++
  [.arrow,.lc,.word varName,.dot,.word "push",.lp,.word "n",.rp,.semi,.rc] ++
  (if fold then [.comma,.str IteratorStable.seed] else []) ++ [.rp,.semi] ++
  (if reverse then [.word varName,.dot,.word "reverse",.lp,.rp,.semi] else []) ++
  [.word "return",.word "ToNumbers",.lp,.word varName,.rp,.semi,.rc]

def definition : Reader Handler := fun ts => do
  let (x,t) ← word (← take [.word "function"] ts)
  let f ← Handler.read x
  if f.wrapper.isNone then
    return ← IteratorStable.Read.definition ts
  let body ← match f with
    | .collect => some (wrapper "forEach" "forEachValues" false false)
    | .left => some (wrapper "reduce" "reduceValues" true false)
    | .right => some (wrapper "reduceRight" "reduceRightValues" true true)
    | _ => none
  return (f,← take body (← take [.lp,.word "array",.rp,.lc] t))

def direct : Reader (Name × Method × Handler) := fun t => do
  let (v,t) ← name t
  let (s,t) ← word (← take [.dot] t)
  let m ← IteratorResizeCallback.Read.method s
  guard (m = .every ∨ m = .someOf ∨ m = .find ∨ m = .findIndex ∨
    m = .findLast ∨ m = .findLastIndex)
  let (x,t) ← word (← take [.lp] t)
  let f ← Handler.read x
  guard f.wrapper.isNone
  return ((v,m,f),← take [.rp] t)

def capture : Reader (Name × Method × Handler) := fun t => do
  let (x,t) ← word t
  let f ← Handler.read x
  let m ← f.wrapper
  guard (supported m)
  let (v,t) ← name (← take [.lp] t)
  return ((v,m,f),← take [.rp] t)

def error : Reader Query := fun t => do
  let ending := take [.semi,.rc,.rp,.semi]
  if let some ((n,m,f),t) := direct t then
    return (⟨⟨n,m,f,.scalar false .undef⟩,true⟩,← ending t)
  let ((n,m,f),t) ← capture t
  return (⟨⟨n,m,f,.captured []⟩,true⟩,← ending t)

def query : Reader Query := fun t => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .lp,.rp,.arrow,.lc] t then
    return ← error t
  if let some t := IteratorResizeCallback.Read.compare t then
    let ((n,m,f),t) ← capture t
    let (xs,t) ← IteratorResizeCallback.Read.items 9 (← take [.comma,.lb] t)
    return (⟨⟨n,m,f,.captured xs⟩,false⟩,← take [.rp,.semi] t)
  if let some t := IteratorResizeCallback.Read.same t then
    let conversion := take [.word "Number",.lp] t
    let ((n,m,f),t) ← direct (conversion.getD t)
    guard (m = .find ∨ m = .findLast ∨ m = .findIndex ∨ m = .findLastIndex)
    let t ← if conversion.isSome then take [.rp] t else some t
    let (d,t) ← datum (← take [.comma] t)
    return (⟨⟨n,m,f,.scalar conversion.isSome d⟩,false⟩,← take [.rp,.semi] t)
  let t ← take [.word "assert",.lp] t
  let neg := take [.bang] t
  let ((n,m,f),t) ← direct (neg.getD t)
  guard (m = .every ∨ m = .someOf)
  return (⟨⟨n,m,f,.scalar false (.flag neg.isNone)⟩,false⟩,← take [.rp,.semi] t)

end Read

def grammar : Grammar Handler Query := ⟨Read.definition,Read.query⟩
def read := grammar.read
def parse := grammar.parse
end JsProof.Test262.TypedRABStable

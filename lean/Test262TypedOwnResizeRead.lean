import Test262TypedOwnResizeJoin

/-!
Whole Script reader for freshly constructed views with a moving
or fixed end. Check the callback, argument sequence, success and
catch updates separately, including the final assertion expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Keys (plan emit)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open IteratorResize (Region)
open Resizable (Block)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

structure Change where
  target : Nat
  success : Text
  failure : Option Text
  deriving Repr, Lean.ToExpr

structure Program where
  has : Bool
  fixed : Bool
  initial : Text
  changes : List Change
  deriving Repr, Lean.ToExpr

namespace Read

def capable := same ++ [.word "typeof",.word "ArrayBuffer",.dot,.word "prototype",.dot,
  .word "resize",.comma,.str (ascii "function"),.rp,.semi]

def query (i : Nat) : Parts := [.word "Reflect",.dot,.word "has",.lp,.word "array",
  .comma,.decimal i,.rp]

def joined : Parts := [.dot,.word "join",.lp,.str [44],.rp]

def inspect : Parts :=
  [.word "function",.word "inspect",.lp,.word "array",.rp,.lc,.word "return",.lb] ++
  query 0 ++ [.comma] ++ query 1 ++ [.comma] ++ query 2 ++ [.comma] ++ query 3 ++
  [.comma] ++ query 4 ++ [.rb] ++ joined ++ [.semi,.rc]

def start : Parts :=
  [.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,.word "TA",.rp,.lc] ++
  binding "BPE" ++ [.word "TA",.dot,.word "BYTES_PER_ELEMENT",.semi] ++ binding "ab" ++
  [.word "new",.word "ArrayBuffer",.lp,.word "BPE",.word "*",.decimal 4,.comma,.lc,
    .word "maxByteLength",.colon,.word "BPE",.word "*",.decimal 5,.rc,.rp,.semi] ++
  binding "array" ++ [.word "new",.word "TA",.lp,.word "ab",.comma,.word "BPE"]

def observation (has : Bool) := same ++
  (if has then [.word "inspect",.lp,.word "array",.rp]
   else [.word "Reflect",.dot,.word "ownKeys",.lp,.word "array",.rp] ++ joined) ++ [.comma]

def dynamic (has : Bool) (t : Tokens) :=
  take (observation has ++ [.word "expected"]) t >>= finish

def literal (has : Bool) : Reader Text := fun t => do
  let (expected,t) ← text (← take (observation has) t)
  return (expected,← finish t)

def amount : Reader Nat := fun t => do
  let t ← take [.word "try",.lc,.word "ab",.dot,.word "resize",.lp] t
  if let some t := take [.word "BPE",.word "*"] t then
    let (n,t) ← nat t
    return (n,← take [.rp,.semi] t)
  if let some t := take [.word "BPE",.rp,.semi] t then return (1,t)
  return (0,← take [.decimal 0,.rp,.semi] t)

def catcher : Parts := [.rc,.word "catch",.lp,.word "_",.rp,.lc]

def update : Reader Text := fun t => do
  let (v,t) ← text (← take [.word "expected",.eq] t)
  return (v,← take [.semi] t)

def growth (has : Bool) : Reader Change := fun t => do
  let (n,t) ← amount t
  let (v,t) ← update t
  return (⟨n,v,none⟩,← dynamic has (← take (catcher ++ [.rc]) t))

def direct (has : Bool) : Reader Change := fun t => do
  let (n,t) ← amount t
  let (v,t) ← literal has (← take (catcher ++ [.rc]) t)
  return (⟨n,v,some v⟩,t)

def last (has : Bool) : Reader Change := fun t => do
  let (n,t) ← amount (← take [.word "var",.word "expected",.semi] t)
  let (good,t) ← update t
  let (bad,t) ← update (← take catcher t)
  return (⟨n,good,some bad⟩,← dynamic has (← take [.rc] t))

def body (has : Bool) : Reader Program := fun t => do
  if let some t := take [.comma,.decimal 2,.rp,.semi] t then
    let (initial,t) ← literal has t
    let (a,t) ← direct has t
    let (b,t) ← direct has t
    let (c,t) ← last has t
    return (⟨has,true,initial,[a,b,c]⟩,t)
  let (initial,t) ← text (← take ([.rp,.semi] ++ binding "expected") t)
  let (a,t) ← growth has (← dynamic has (← take [.semi] t))
  let (b,t) ← growth has t
  let (c,t) ← growth has t
  let (d,t) ← growth has t
  return (⟨has,false,initial,[a,b,c,d]⟩,t)

end Read

def parse (t : Tokens) : Option Program := do
  let t ← take Read.capable t
  let (has,t) := match take Read.inspect t with
    | some t => (true,t)
    | none => (false,t)
  let (p,t) ← Read.body has (← take Read.start t)
  let [] ← TypedSpecies.Read.endPass t | none
  return p
end JsProof.Test262.TypedOwnResize

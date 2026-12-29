import Test262TypedLocaleResizeHelper

/-!
Capture and restore both original numeric methods. The closure must
decrement its own counter before resize and call the correct saved
method with the original this binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)

namespace Read

def proto (big : Bool) := if big then "BigInt" else "Number"
def prior (big : Bool) :=
  if big then "oldBigIntPrototypeToLocaleString" else "oldNumberPrototypeToLocaleString"

def location (big : Bool) : List KeyedTable.Read.Atom :=
  [.word (proto big),.dot,.word "prototype",.dot,.word "toLocaleString"]

def save (big : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word (prior big),.eq] t
  take [.semi] (← take (location big) t)

def restore (big : Bool) (t : Tokens) : Option Tokens := do
  take [.eq,.word (prior big),.semi] (← take (location big) t)

def beginLoop : Reader Piece := fun t => do
  let t ← take [.word "CreateResizableArrayBuffer",.lp] (← take IteratorResize.Read.loop t)
  let (4,t) ← width t | none
  let (8,t) ← width (← take [.comma] t) | none
  let (x,t) ← name (← take [.rp,.semi,.word "const"] t)
  let t ← take [.eq,.word "new",.word "ctor",.lp,.word "rab"] t
  let t ← match x with
    | .fixed => take [.comma,.decimal 0,.comma,.decimal 4] t
    | .tracking => some t
    | _ => none
  return (.beginLoop (decide (x = .fixed)),
    ← take [.rp,.semi,.word "let",.word "resizeAfter",.eq,.decimal 2,.semi] t)

def install (big : Bool) : Reader Piece := fun t => do
  let t ← take [.eq,.word "function",.lp,.rp,.lc,.word "--",.word "resizeAfter",.semi,
    .word "if",.lp,.word "resizeAfter",.word "==",.decimal 0,.rp,.lc]
    (← take (location big) t)
  let (n,t) ← width (← take [.word "rab",.dot,.word "resize",.lp] t)
  let t ← take [.rp,.semi,.rc,.word "return"] t
  let ⟨.word saved,_,false⟩::t := t | none
  guard (saved = prior big)
  return (.install big n,← take [.dot,.word "call",.lp,.word "this",.rp,.semi,.rc,.semi] t)

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  if let some (s,t) := IteratorStable.Read.setup t then return (.setup s,t)
  if let some (m,t) := IteratorStable.Read.mutation t then return (.step (.mutate m),t)
  if let some (a,t) := check t then return (.step a,t)
  if let some t := helper t then return (.helper,t)
  if let some t := save false t then return (.save,← save true t)
  if let some t := restore false t then return (.restore,← restore true t)
  if let some p := beginLoop t then return p
  if let some p := install false t then return p
  install true t

end Read
end JsProof.Test262.TypedLocaleResize

import ObjectIteratorIndexedDrain
import ObjectIteratorIndexedTransfer
import ObjectTypedArrayElement
import Test262TypedArrayIndexFill
import Test262TypedArrayConstructorRead
import Test262IteratorIndexed

/-!
Parse an initialized concrete TypedArray and a sequence of ordinary
Array iterator next requests. The initializer is a dense Array, not
a view or a numeric length. No writes or buffer aliases are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)
open TypedArrays (Fixed Element)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell)
open DataViews (Bytes zeros)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorIndexed.lexAll

inductive Command where
  | next (keep : Bool)
  | check (k : IteratorIndexed.Field) (v : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Element
  contents : Column
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorIndexed.Read (next observe commands wellKnown)

def command : Reader Command := fun t => do
  if let some t := take [.word "result",.eq] t then return (.next true,← next t)
  if let some t := next t then return (.next false,t)
  let (.check k v,t) ← observe t | none
  return (.check k v,t)

def isCheck : Command → Bool
  | .check .. => true
  | _ => false

end Read

def parse (t : Tokens) : Option Program := do
  let (ctor,t) ← word (← take [.word "var",.word "array",.eq,.word "new"] t)
  let k ← TypedArrayConstructors.concrete ctor
  let (vs,t) ← IteratorStream.Read.list datum (← take [.lp] t)
  let t ← IteratorIndexed.Read.wellKnown
    (← take [.rp,.semi,.word "var",.word "iterator",.eq,.word "array"] t)
  let (cmds,[]) ← IteratorIndexed.Read.commands Read.command 48
    (← take [.lp,.rp,.semi,.word "var",.word "result",.semi] t) | none
  guard (cmds.any Read.isCheck)
  return ⟨k,vs,cmds⟩
end JsProof.Test262.IteratorBuffer

import Test262TypedWith
import Test262TypedSetStoreReceiver

/-!
A mutable helper receiver, one assignment inside valueOf, and two array
assertions. Both the pre-copy edit and the caller-visible source are read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedSetGate (isBig)
open TypedSetStore (Edit Edits Applied Concrete Memory Hooks State image recordEdit)
open TypedStaticStore (record)
open TypedArrayStates (targetId)
open TypedWith (Image Copied input)
open TypedSameType (Independent)
open TypedSpan (Every every)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  family : Family
  initial : Column
  write : Nat
  stored : Datum
  replacement : Datum
  index : Datum
  result : Column
  final : Column
  deriving Repr, Lean.ToExpr

namespace Read
open TypedWith.Read (ctor applyTo method compare)
open TypedCallback.Read (nat)

def beginCall : Reader Family := fun t => do
  if let some t := TypedWith.Read.arrow t then return (.numeric,t)
  let (.big,t) ← TypedCallback.Read.family t | none
  return (.big,t)

def literal : Reader Column := fun t => do
  TypedSetGate.Read.literal 11 (← take [.lb] t)

def close : Parts := [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
  .str (ascii "immutable"),.rb,.rp,.semi]

end Read

def parse (t : Tokens) : Option Program := do
  let (k,t) ← Read.beginCall t
  let (xs,t) ← Read.literal (← take (TypedWith.Read.ctor "arr") t)
  let t ← take ([.rp,.rp,.semi] ++ TypedWith.Read.method "value" ++ [.word "arr",.lb]) t
  let (i,t) ← TypedCallback.Read.nat t
  let (x,t) ← datum (← take [.rb,.eq] t)
  let (y,t) ← datum (← take [.semi,.word "return"] t)
  let t ← take ([.semi,.rc,.rc,.semi] ++ TypedWith.Read.compare ++ TypedWith.Read.applyTo "arr") t
  let (index,t) ← datum t
  let (out,t) ← Read.literal (← take [.comma,.word "value",.rp,.comma] t)
  let (after,t) ← Read.literal (← take (TypedWith.Read.compare ++ [.word "arr",.comma]) (← finish t))
  let [] ← take Read.close (← finish t) | none
  return ⟨k,xs,i,x,y,index,out,after⟩
end JsProof.Test262.TypedWithEdit

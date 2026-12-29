import Test262TypedSetTablesRead

/-!
Two endian-specific maps of numeric assertions. Keep the literal
type, including signed zero and the binary64 rounding of decimals.
String elements are intentionally excluded from the expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word number Reader)
open TypedCallback.Read (finish)

abbrev Tokens := Lex.Tokens
abbrev lexAll := TypedCallback.lexAll

structure Entry where
  name : String
  expected : Column
  deriving Lean.ToExpr, Repr

structure Input where
  sample : Column
  assigned : Datum
  index : Nat
  deriving Lean.ToExpr, Repr

structure Tables where
  little : List Entry
  big : List Entry
  deriving Lean.ToExpr, Repr

structure Program where
  tables : Tables
  input : Input
  deriving Lean.ToExpr, Repr

inductive Piece where
  | start (little : Bool)
  | entry (item : Entry) (comma : Bool)
  | stop
  | probe
  | choose
  | body (input : Input)
  deriving Lean.ToExpr, Repr

namespace Read

def array : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← number t
    if let some t := take [.rb] t then return ([.number x],t)
    let (xs,t) ← array n (← take [.comma] t)
    return (.number x :: xs,t)

def entry : Reader Piece := fun t => do
  let (k,t) ← word t
  guard ((Family.numeric.elements true).any fun e => decide (e.name = k))
  let (xs,t) ← array 9 (← take [.colon,.lb] t)
  let comma := take [.comma] t
  return (.entry ⟨k,xs⟩ comma.isSome,comma.getD t)

def probe (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "isLittleEndian",.eq,.word "new",.word "Uint8Array",
    .lp,.word "new",.word "Uint16Array",.lp,.lb,.decimal 1,.rb,.rp,.dot,.word "buffer",
    .rp,.lb,.decimal 0,.rb] t
  let ⟨.equal true true,_,_⟩::t := t | none
  take [.decimal 0,.semi] t

def choose (t : Tokens) := take [.word "var",.word "expected",.eq,.word "isLittleEndian",
  .word "?",.word "expectedLittleEndian",.colon,.word "expectedBigEndian",.semi] t

def callback : Reader Input := fun t => do
  let ((.ordinary,true),t) ← TypedSetTables.Read.helper t | none
  let (.otherFloat,t) ← TypedSetTables.Read.choose "other" .numeric t | none
  let t ← take [.word "var",.word "sample",.eq,.word "new",.word "TA",.lp,
    .word "makeCtorArg",.lp,.lb] t
  let (xs,t) ← array 9 t
  let t ← take [.rp,.rp,.semi,.word "var",.word "src",.eq,.word "new",.word "other",
    .lp,.word "sample",.dot,.word "buffer",.comma,.decimal 0,.comma,.decimal 2,.rp,.semi,
    .word "src",.lb,.decimal 0,.rb,.eq] t
  let (assigned,t) ← number t
  let (i,t) ← TypedCallback.Read.nat (← take [.semi,.word "var",.word "result",.eq,
    .word "sample",.dot,.word "set",.lp,.word "src",.comma] t)
  let t ← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,.word "sample",
    .comma,.word "expected",.lb,.word "TA",.dot,.word "name",.rb,.rp,.semi] t
  let t ← finish (← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",
    .comma,.word "undefined"] t)
  return (⟨xs,.number assigned,i⟩,← take (TypedSetTables.Read.endOf .ordinary .mutable) t)

end Read
end JsProof.Test262.TypedMixedSet

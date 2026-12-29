import Test262TypedColumn
import Test262TypedSearch

/-!
Parse primitive initializer lists without pre-converting undefined
or NaN. Distinguish the full numeric constructor list and the separate
floating-only helper pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearchNaN
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

open TypedSearch (Call Queries)
open DataViews (Encoding History Admits)
open TypedColumn (normalize image Built ready)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSearch.lexAll

structure Batch where
  floating : Bool
  raw : Column
  calls : List Call
  deriving Repr, Lean.ToExpr

abbrev Program := List Batch

namespace Read

def items : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← datum t
    if let .text _ := x then none
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← items n (← take [.comma] t)
    return (x::xs,t)

def batch (floating : Bool) : Reader Batch := fun t => do
  let ctor := if floating then "FloatArray" else "TA"
  let t ← take ([.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,
    .word ctor,.comma,.word "makeCtorArg",.rp,.lc] ++ binding "sample" ++
    [.word "new",.word ctor,.lp,.word "makeCtorArg",.lp,.lb]) t
  let (xs,t) ← items 11 t
  let (calls,t) ← TypedSearch.Read.checks .absent 25 (← take [.rp,.rp,.semi] t)
  guard (!calls.isEmpty)
  let arg : Parts := if floating then [.comma,.word "floatArrayConstructors"] else []
  return (⟨floating,xs,calls⟩,← take ([.rc] ++ arg ++ [.rp,.semi]) t)

end Read

def parse (t : Tokens) : Option Program := do
  let (a,t) ← Read.batch false t
  if t.isEmpty then return [a]
  let (b,[]) ← Read.batch true t | none
  return [a,b]

def roster (only half : Bool) :=
  if only then TypedArrayFamily.floats half else Family.numeric.elements half

theorem member {e : Element} {only half : Bool} (ok : e ∈ roster only half) :
    e ∈ roster only true := by
  cases only with
  | true =>
    cases half with
    | true => exact ok
    | false =>
      cases ok with
      | head => exact .head _
      | tail _ rest =>
        cases rest with
        | head => exact .tail _ (.head _)
        | tail _ no => cases no
  | false =>
    exact (Family.admitted .numeric e true).mpr
      ⟨((Family.admitted .numeric e half).mp ok).1,.inl rfl⟩
end JsProof.Test262.TypedSearchNaN

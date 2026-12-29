import Test262TypedRABStableRun

/-!
Only two callback definitions are admitted. The mapper explicitly
records the input before testing the output against the incremented
value. The filter compares the selected cells, after number conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Handler)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (State Memory initial project sink value validated Creates creates Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayIndex (Filled exactCell)

abbrev Tokens := IteratorStable.Tokens
def lexAll := IteratorStable.lexAll
abbrev Parts := List KeyedTable.Read.Atom

inductive Operation where
  | mapping | filtering
  deriving DecidableEq, Lean.ToExpr, Repr

def Operation.method : Operation → Method
  | .mapping => .map
  | .filtering => .filter

def Operation.handler : Operation → Handler
  | .mapping => .gather
  | .filtering => .guardedEven

structure Query where
  view : Name
  op : Operation
  expected : Option (List Datum)
  deriving Repr, Lean.ToExpr

abbrev Piece := Part Operation Query
abbrev Script := Module Operation Query

namespace Read
open IteratorStable.Read (isBig ith assertion)

def mapBody : Parts :=
  [.word "function",.word "MapGathering",.lp,.word "array",.rp,.lc,
   .word "const",.word "values",.eq,.lb,.rb,.semi,
   .word "function",.word "GatherValues",.lp,.word "n",.comma,.word "ix",.rp,.lc,
   .word "assert",.dot,.word "sameValue",.lp,.word "ix",.comma,
   .word "values",.dot,.word "length",.rp,.semi,.word "values",.dot,.word "push",
   .lp,.word "n",.rp,.semi] ++ isBig [.word "n"] ++
  [.word "return",.word "n",.plus,.bigint 1,.semi,.rc,
   .word "return",.word "n",.plus,.decimal 1,.semi,.rc,
   .word "const",.word "newValues",.eq,.word "array",.dot,.word "map",.lp,
   .word "GatherValues",.rp,.semi,.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,
   .semi,.word "i",.word "<",.word "values",.dot,.word "length",.semi,.word "++",
   .word "i",.rp,.lc] ++ isBig (ith "values") ++ assertion (.bigint 1) ++
   [.rc,.word "else",.lc] ++ assertion (.decimal 1) ++ [.rc,.rc,
    .word "return",.word "ToNumbers",.lp,.word "values",.rp,.semi,.rc]

def declaration : Reader Operation := fun t => do
  if let some t := take mapBody t then return (.mapping,t)
  let (.guardedEven,t) ← IteratorStable.Read.definition t | none
  return (.filtering,t)

def invoke (compare : Bool) : Reader (Name × Operation) := fun t => do
  if let some t := take [.word "MapGathering",.lp] t then
    let (x,t) ← name t
    return ((x,.mapping),← take [.rp] t)
  let t ← if compare then take [.word "ToNumbers",.lp] t else some t
  let (x,t) ← name t
  let t ← take [.dot,.word "filter",.lp,.word "isEven",.rp] t
  let t ← if compare then take [.rp] t else some t
  return ((x,.filtering),t)

def query : Reader Query := fun t => do
  if let some t := take throwing t then
    let ((x,op),t) ← invoke false t
    return (⟨x,op,none⟩,← take [.semi,.rc,.rp,.semi] t)
  let ((x,op),t) ← invoke true (← IteratorResizeCallback.Read.compare t)
  let (xs,t) ← IteratorResizeCallback.Read.items 9 (← take [.comma,.lb] t)
  return (⟨x,op,some xs⟩,← take [.rp,.semi] t)

end Read

def grammar : Grammar Operation Query := ⟨Read.declaration,Read.query⟩
def read := grammar.read
def parse := grammar.parse
def grouped (items : List Piece) : Option Script := IteratorStable.assemble items
end JsProof.Test262.TypedRABResult

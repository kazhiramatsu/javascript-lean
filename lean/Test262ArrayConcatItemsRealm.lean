import Test262ArrayConcatItemsRead

/-!
An ordinary caller uses a pristine Array prototype and @@species lookup.
The concat result receives fresh data properties and a separate final
length write. The receiver has the sole Array brand among the inputs in
this profile. The argument reader can also raise a fresh Test262Error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open Arguments.Selection (duplicate linked)

def getter := ArrayCopy.numberId
def defineId := ArrayCopy.speciesId
def symbolCtor := ArrayCopy.userProto
def spread := Symbols.Constant.isConcatSpreadable.id
def spreadKey := Key.symbol spread
def methodKey := key "concat"
def arrayMethods :=
  IteratorCells.arrayPrototype.put methodKey (.data (.object methodId) true false true)

def constructor : Object :=
  let c := ArrayAt.fn.put (key "prototype") (.data (.object root) false false false)
  c.put (key "defineProperty") (.data (.object defineId) true false true)

def symbol : Object :=
  ArrayAt.fn.put (key "isConcatSpreadable") (.data (.symbol spread) false false false)

def initial (s c g : Object) : Memory :=
  let h := ArrayCopy.initial .sorted s c g
  let h := (h.setNode arrayProto arrayMethods).setNode objectCtor constructor
  h.setNode symbolCtor symbol

def Reads (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  Get IteratorCells.invoke h i k (.object i) h.nodes.length (.normal v,h)

theorem installed (c g : Object) :
    let h := initial (literal []) c g
    Reads h source methodKey (.object methodId) ∧
    Reads h arrayProto methodKey (.object methodId) ∧
    Reads h methodId (key "call") (.object callId) ∧
    Reads h objectCtor (key "defineProperty") (.object defineId) ∧
    Reads h symbolCtor (key "isConcatSpreadable") (.symbol spread) :=
  ⟨checked_get rfl,checked_get rfl,checked_get rfl,checked_get rfl,checked_get rfl⟩

abbrev Brand := Memory → ObjectId → Option (Outcome State Bool)
def ordinary (h : Memory) (i : ObjectId) : Option (Outcome State Bool) :=
  if i = source ∨ i = arrayProto then some (.normal true,h)
  else if i = control then some (.normal false,h)
  else none

def getterCalls := ArrayCopy.barrier control getter

def species (brand : Brand) : ArraySpecies.Ops State :=
  {IteratorCells.species with isArray := brand}

def build (brand : Brand) (calls : Calls State) : ArrayConcat.Ops State :=
  let r := ArrayCopy.range .plain calls
  let base := {r.edit.base with box:=ArrayBorrow.box}
  let e := {r.edit with base:=base,allocate:=ArraySpecies.create (species brand),put:=IteratorMutate.put}
  ⟨{r with edit:=e},spread,brand⟩

def ops := build ordinary getterCalls

def arguments (twice : Bool) : List V :=
  if twice then [.object control,.object control] else [.object control]

theorem species_first {h i target t}
    (ok : ArrayConcat.beginCall ops h (.object source) = some (.normal (i,target),t)) :
    i = source ∧ ArraySpecies.create (species ordinary) h source 0 = some (.normal target,t) := by
  obtain ⟨boxed,box,made⟩ := ArrayConcat.begin_iff.mp ok
  cases box
  exact ⟨rfl,made⟩

theorem spreadable {h : Memory} (valid : checkedField h control spreadKey (flag true) = true) :
    ArrayConcat.spreadable ops h control = some (.normal true,h) := by
  have read : ops.range.edit.base.get h control spreadKey = some (.normal (flag true),h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true valid) getterCalls)
  exact ArrayConcat.explicit_flag (ops:=ops) (i:=control) (x:=flag true) read (by intro eq;cases eq)
end JsProof.Test262.ArrayConcatItems

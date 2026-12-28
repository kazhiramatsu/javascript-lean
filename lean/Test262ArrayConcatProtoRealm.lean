import Test262ArrayConcatProtoRead

/-!
Only ordinary data properties of the RegExp and Function families are
accessible in the fragment. Preserve the function length and the RegExp
lastIndex attributes independently of indexed assignments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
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
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open Defaults (Formal arity)

def functionCtor := 31
def regexpCtor := 32
def regexpProto := 33
def protoKey := key "prototype"
def lastIndexKey := key "lastIndex"

def Kind.ctor : Kind → Nat
  | .functionObject => functionCtor
  | .regexp => regexpCtor

def Kind.proto : Kind → Nat
  | .functionObject => functionProto
  | .regexp => regexpProto

def Literal.object (hint : Text) : Literal → Object
  | .fn ps => { (ArrayFormals.function ps).slots hint .data with prototype:=some functionProto }
  | .regexp _ =>
    Object.put {prototype:=some regexpProto} lastIndexKey (.data (num 0) true false false)

def Literal.valid : Literal → Bool
  | .fn _ => true
  | .regexp x => (RegExpSyntax.literal ("/" ++ x ++ "/")).isSome

def parent (k : Kind) :=
  let a := plain.put (key "constructor") (.data (.object k.ctor) true false true)
  match k with
  | .functionObject =>
    let b := a.put (key "call") (.data (.object callId) true false true)
    b.put lengthKey (.data (num 0) false false true)
  | .regexp => a

def ctor (k : Kind) :=
  ArrayAt.fn.put protoKey (.data (.object k.proto) false false false)

def initial (x : Literal) : Memory :=
  let g := plain.put (key x.kind.name) (.data (.object control) true true false)
  let h := ArrayConcatItems.initial (literal []) (x.object (ascii x.kind.name)) g
  let h := h.setNode functionProto (parent .functionObject)
  {h with nodes:=h.nodes ++ [ctor .functionObject,ctor .regexp,parent .regexp]}

theorem fn_length (ps : List Formal) (name : Text) :
    ((Literal.fn ps).object name).own lengthKey =
      some (.data (num (arity ps)) false false true) :=
  FunctionMetadata.slots_length (ArrayFormals.function ps) name .data

theorem re_length (x : String) (name : Text) :
    ((Literal.regexp x).object name).own lengthKey = none ∧
    ((Literal.regexp x).object name).own lastIndexKey =
      some (.data (num 0) true false false) := ⟨rfl,rfl⟩

theorem installed (x : Literal) :
    Reads (initial x) x.kind.ctor protoKey (.object x.kind.proto) ∧
    Reads (initial x) global (key x.kind.name) (.object control) ∧
    (initial x).node x.kind.proto = some (parent x.kind) := by
  cases x <;> exact ⟨checked_get rfl,checked_get rfl,rfl⟩

def Slot.key : Slot → Key
  | .index i => indexKey i
  | .length => lengthKey
  | .spread => spreadKey

def Ref.target (kind : Kind) (r : Ref) := if r.inherited then kind.proto else control
end JsProof.Test262.ArrayConcatProto

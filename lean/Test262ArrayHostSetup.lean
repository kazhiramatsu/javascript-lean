import Test262ArrayHostRealm
import ObjectArgumentsMap

/-!
A Number receiver is boxed by the array search, after both
prototype writes. A mapped arguments object is only assigned outside
its parameter map. Formal parameters are never subsequently reassigned.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHost
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (eq3 returned)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (numberProto objectCtor errorProto)
open ArrayDelete.Read (location)
open Defaults (Formal arity)
open ArraySearch (Method Ops Trail Request)
open ArraySearch.Gap (Replayed Plain)

def numberCtor := 26

def numberHeap : Memory :=
  let h := (base plain).setNode control freshFn
  (h.allocate (freshFn.put (key "prototype") (.data (.object numberProto) false false false))).2

def numberSetup (i n : Nat) : Option Memory := do
  guard (checkedField numberHeap numberCtor (key "prototype") (.object numberProto))
  let h ← OrdinaryIndex.put IteratorCells.invoke numberHeap numberProto i (.object control)
  guard (checkedField h numberCtor (key "prototype") (.object numberProto))
  setValue h numberProto lengthKey (num n)

def hostFn (params : List Formal) (xs : List Entry) :=
  OrdinaryIndex.fill IteratorCells.invoke source (base (ArrayFormals.receiver params))
    (xs.map fun x => (x.1,.primitive x.2))

def argsNode (xs : List Datum) := Arguments.visible root (xs.map Value.primitive)

def mappedNode (x : Datum) := Arguments.visible root [.primitive x,.object control]
def mappedStart (x : Datum) := ((base (mappedNode x)).setNode control freshFn).setNode expected freshFn

def mapped (x : Datum) (index : Nat) : Option Memory := do
  guard (decide (2 ≤ index))
  OrdinaryIndex.put IteratorCells.invoke (mappedStart x) source index (.object expected)

def nested (x y : Datum) :=
  let o := Arguments.visible root [.primitive x,.object control,.primitive y,.object root]
  (base o).setNode control (Arguments.visible root [])

def shadowNode := Arrays.build (some arrayProto) 1 [some (.object root)]

def shadow (index : Nat) : Option Memory := do
  let h ← ArrayDelete.write (base plain) arrayProto index (.object objectCtor)
  guard (checkedField h objectCtor (key "prototype") (.object root))
  return h.setNode source shadowNode

def setup : Host → Option Memory
  | .branded b first n entry => b.build first n entry
  | .arguments _ xs => some (base (argsNode xs))
  | .callable ps xs => hostFn ps xs
  | .number _ n i => numberSetup i n
  | .mapped x i => mapped x i
  | .nested x y => some (nested x y)
  | .shadow i => shadow i

def receiver : Host → V
  | .number n .. => num n
  | _ => .object source

variable {h : Memory} {i n : Nat} {x y : Datum} {ps : List Formal} {xs : List Entry}

theorem number_writes (ok : numberSetup i n = some h) :
    ∃ t, OrdinaryIndex.Stored IteratorCells.invoke numberHeap numberProto i (.object control) t ∧
      Set IteratorCells.invoke t numberProto lengthKey (num n) (.object numberProto)
        t.nodes.length (.normal true,h) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,stored,rest⟩ := unpack rest
  obtain ⟨_,_,assignedLength⟩ := unpack rest
  exact ⟨_,OrdinaryIndex.put_iff.mp stored,assigned assignedLength⟩

theorem function_length (ok : hostFn ps xs = some h) :
    ∃ z, h.node source = some z ∧ z.own lengthKey =
      some (.data (num (arity ps)) false false true) := by
  have fill := OrdinaryIndex.fill_iff.mp ok
  have first : (base (ArrayFormals.receiver ps)).node source = some (ArrayFormals.receiver ps) := rfl
  obtain ⟨z,hit,frame,_⟩ := fill.preserves first
  exact ⟨z,hit,frame.trans (ArrayFormals.function_length _)⟩

theorem arguments_length (args : List Datum) :
    (argsNode args).own lengthKey = some (Arguments.size args.length) := by
  rw [argsNode,Arguments.initial_length,List.length_map]

theorem shadowed (ok : shadow i = some h) :
    h.node source = some shadowNode ∧
    shadowNode.own (indexKey 0) = some (.fresh (.object root)) ∧
    ∃ t, ArrayDelete.Written (base plain) arrayProto i (.object objectCtor) t ∧
      h.node arrayProto = t.node arrayProto := by
  obtain ⟨t,put,rest⟩ := unpack ok
  obtain ⟨_,_,done⟩ := unpack rest
  cases done
  have ran := ArrayDelete.written put
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := ran
  have hit : t.node source = some plain := by
    rw [eq,Heap.node_setNode_other _ (show source ≠ arrayProto by decide)]
    rfl
  exact ⟨Heap.node_setNode hit _,rfl,t,ArrayDelete.written put,
    Heap.node_setNode_other _ (by decide) _⟩
end JsProof.Test262.ArrayHost

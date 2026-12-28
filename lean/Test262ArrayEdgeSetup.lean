import Test262ArrayEdgeRead

/-!
Use ordinary indexed properties for the large object and true array
semantics for the small accumulator and its pairs. Large integer keys
are ordinary string properties. They do not modify length on assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

def pushId := 25
def fillId := 26
def copyId := 27

def startState (n : Nat) (xs : List Entry) : Memory :=
  let h := installed .reduceRight (IteratorCells.sized n xs) (literal []) plain
  let base := IteratorCells.arrayPrototype.put (key "reduceRight") (.data (.object methodId) true false true)
  let a := base.put (key "push") (.data (.object pushId) true false true)
  let a := a.put (key "fill") (.data (.object fillId) true false true)
  let a := a.put (key "copyWithin") (.data (.object copyId) true false true)
  let f : Object := {prototype:=some functionProto}
  let u := (h.setNode arrayProto a).allocate f
  ((u.2.allocate f).2.allocate f).2

def resolved (h : Memory) (name : String) (id : ObjectId) : Bool :=
  checkedField h arrayCtor (key "prototype") (.object arrayProto) &&
  checkedField h arrayProto (key name) (.object id) &&
  checkedField h id (key "call") (.object callId)

def write (h : Memory) (e : Entry) :=
  setValue h source (indexKey e.1) (.primitive e.2)

def writes : Memory → List Entry → Option Memory
  | h,[] => some h
  | h,e::es => do writes (← write h e) es

inductive Written : Memory → List Entry → Memory → Prop
  | done : Written h [] h
  | more : Set IteratorCells.invoke h source (indexKey e.1) (.primitive e.2) (.object source)
      h.nodes.length (.normal true,t) → Written t es u → Written h (e::es) u

def Block.fields (b : Block) : Properties.Fields :=
  {value:=some (.primitive b.item),enumerable:=some b.enumerable,
   configurable:=some b.configurable,writable:=some b.writable}

def install (h : Memory) (b : Block) : Option Memory := do
  let o ← h.node source
  let next ← Properties.define o (indexKey b.index) b.fields
  return h.setNode source next

def Edit.setup (e : Edit) : Option Memory := do
  let h ← ArrayEdge.writes (startState e.size e.initial) e.writes
  match e.set with
  | none => return h
  | some b => install h b

variable {h t : Memory} {xs : List Entry} {b : Block} {name : String} {id : ObjectId}

theorem resolved_call (yes : resolved h name id = true) :
    Get IteratorCells.invoke h arrayProto (key name) (.object arrayProto) h.nodes.length
      (.normal (.object id),h) ∧
    Get IteratorCells.invoke h id (key "call") (.object id) h.nodes.length
      (.normal (.object callId),h) := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨checked_get (Bool.and_eq_true_iff.mp left).2,checked_get right⟩

theorem writes_iff : writes h xs = some t ↔ Written h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok;exact .done
    | cons a xs ih =>
      rw [writes] at ok
      obtain ⟨_,step,rest⟩ := unpack ok
      exact .more (assigned step) (ih rest)
  · intro run
    induction run with
    | done => rfl
    | more set _ ih =>
      rw [writes,write,setValue,set.strict_success]
      exact ih

theorem installed_block (ok : install h b = some t) :
    ∃ o next, h.node source = some o ∧
      Properties.Applied o (indexKey b.index) b.fields next ∧ t.node source = some next ∧
      ∀ j, j ≠ source → t.node j = h.node j := by
  obtain ⟨o,hit,rest⟩ := unpack ok
  obtain ⟨next,defined,done⟩ := unpack rest
  cases done
  exact ⟨o,next,hit,Properties.define_iff.mp defined,Heap.node_setNode hit _,
    fun _ ne => Heap.node_setNode_other h ne _⟩
end JsProof.Test262.ArrayEdge

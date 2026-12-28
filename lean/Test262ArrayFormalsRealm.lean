import Test262ArrayFormalsSyntax
import ObjectIndexedWrites

/-!
The projected function object obtains its descriptors through the
normal function metadata rules. Indexed assignment uses ordinary Set,
so even far-away indexed properties cannot enlarge the length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFormals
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
open Defaults (Formal arity)
open FunctionMetadata (FunctionValue)
def resultKey := key "testResult"

def function (params : List Formal) : FunctionValue :=
  ⟨.regular,none,params,true⟩

def receiver (params : List Formal) : Object :=
  { (function params).slots (ascii "obj") .data with prototype := some functionProto }

def Program.initial (p : Program) :=
  installed p.method (receiver p.formals) plain (variableSlot plain resultKey (flag p.test))

def Program.entries (p : Program) : OrdinaryIndex.Entries :=
  p.fields.map fun x => (x.1,.primitive x.2)

def Program.setup (p : Program) :=
  OrdinaryIndex.fill IteratorCells.invoke source p.initial p.entries

variable {p : Program} {h : Memory}

theorem function_length (params : List Formal) :
    (receiver params).own lengthKey = some (.data (num (arity params)) false false true) :=
  FunctionMetadata.slots_length (function params) (ascii "obj") .data

theorem function_name (params : List Formal) :
    (receiver params).own (key "name") = some (.data (str "obj") false false true) := rfl

theorem initialized (ok : p.setup = some h) :
    OrdinaryIndex.Filled IteratorCells.invoke source p.initial p.entries h ∧
    ∃ z, h.node source = some z ∧ z.prototype = some functionProto ∧
      z.own lengthKey = some (.data (num (arity p.formals)) false false true) := by
  have fill := OrdinaryIndex.fill_iff.mp ok
  have first : p.initial.node source = some (receiver p.formals) := rfl
  obtain ⟨z,hit,frame,proto,_⟩ := fill.preserves first
  exact ⟨fill,z,hit,proto,frame.trans (function_length _)⟩

theorem length_read (ok : p.setup = some h) :
    Get IteratorCells.invoke h source lengthKey (.object source) h.nodes.length
      (.normal (num (arity p.formals)),h) := by
  obtain ⟨_,_,hit,_,len⟩ := initialized ok
  have found := (Search.own (n:=0) hit len).mono
    (Nat.lt_of_le_of_lt (Nat.zero_le source) (Heap.node_lt hit))
  exact ⟨_,found,.data⟩

theorem plain_read (ok : p.setup = some h) (simple : ∀ x ∈ p.formals, x.init = none) :
    Get IteratorCells.invoke h source lengthKey (.object source) h.nodes.length
      (.normal (num p.formals.length),h) := by
  rw [← Defaults.arity_plain _ simple]
  exact length_read ok

theorem default_read (ok : p.setup = some h) (before after : List Formal) (name init)
    (splitAt : p.formals = before ++ ⟨name,some init⟩ :: after)
    (simple : ∀ x ∈ before, x.init = none) :
    Get IteratorCells.invoke h source lengthKey (.object source) h.nodes.length
      (.normal (num before.length),h) := by
  have a := length_read ok
  rw [splitAt,Defaults.arity_until _ _ _ _ simple] at a
  exact a
end JsProof.Test262.ArrayFormals

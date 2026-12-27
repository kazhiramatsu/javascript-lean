import Test262ClassPrivateOrderOneLaws

/-!
Rest assignment forms the reference before allocating its result.
The admitted empty array drains the cursor in the first step, so no
IteratorClose follows the failed write. Object rest uses CopyDataProperties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

def emptyCursor (h : World) (list : Bool) := if list then arrayCursor [] h else plainCursor {} h

def objectRest (src : ObjectId) : Extract := fun h => do
  let (id,t) := h.allocate {}
  let ⟨.normal (),u,_⟩ ← Copy.run (Assign.ordinary inert) t id (.object src) [] | none
  return (.normal (.object id),u)

def arrayRest (src : ObjectId) : Extract := fun h => do
  let (id,t) := h.allocate (array [])
  let (.normal size,u) ← get inert t src Assign.lengthKey (.object src) t.nodes.length | none
  guard (decide (size = num 0))
  return (.normal (.object id),u)

def gather (list : Bool) (src : ObjectId) : Extract :=
  if list then arrayRest src else objectRest src

def rest (list : Bool) (a : Address) (h : World) : Option (Outcome Memory V) :=
  let c := emptyCursor h list
  assign (some a) (gather list c.source) c.heap

def Rest (list : Bool) (a : Address) (h : World) (out : Outcome Memory V) :=
  let c := emptyCursor h list
  Assigned (some a) (gather list c.source) c.heap out

variable {h t : World} {id src : ObjectId} {a : Address} {list : Bool} {out : Outcome Memory V}

theorem copied (empty : h.node src = some {}) (id : ObjectId) :
    Copy.Copies (Assign.ordinary inert) h id (.object src) []
      ⟨.normal (),h,[.keys src (.normal [])]⟩ := by
  apply Copy.copies_iff.mp
  rw [Copy.ordinary_program]
  have keys : (Copy.operations (Assign.ordinary inert)).keys h src = some (.normal [],h) :=
    Assign.ordinary_keys empty inert Assign.noBox
  rw [Assign.snapshot _ keys]
  rfl

theorem object_rest (empty : h.node src = some {}) :
    objectRest src h = some (.normal (.object h.nodes.length),(h.allocate {}).2) := by
  have kept := Heap.allocate_preserves empty ({} : Object)
  exact repack (Copy.copies_iff.mpr (copied kept h.nodes.length)) rfl

theorem array_rest (empty : h.node src = some (array [])) :
    arrayRest src h = some (.normal (.object h.nodes.length),(h.allocate (array [])).2) := by
  have kept := Heap.allocate_preserves empty (array [])
  have length := data_read (v := num 0) (k := Assign.lengthKey)
    (b := true) (e := false) (c := false) (live h (array [])) kept rfl
  refine repack length ?_
  exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) rfl

theorem rest_iff : rest list a h = some out ↔ Rest list a h out :=
  assign_iff (address := some a) (extract := gather list (emptyCursor h list).source)
    (h := (emptyCursor h list).heap) (out := out)

theorem rest_missing (list : Bool) (absent : Classes.findSlot h a = none) :
    let c := emptyCursor h list
    let value := if list then array [] else ({} : Object)
    rest list a h = some (.typeError,(c.heap.allocate value).2) := by
  cases list with
  | false =>
    have result := object_rest (h.node_allocate ({} : Object))
    exact missing_after (extract := objectRest _) result absent
  | true =>
    have result := array_rest (Heap.allocate_preserves (h.node_allocate (array [])) ({} : Object))
    exact missing_after (extract := arrayRest _) result absent
end JsProof.Test262.ClassPrivateOrder

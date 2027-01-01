import FlowClassSearchMethods
import ObjectArrayEdit

/-! One set of hooks for slice, splice and the four end operations.
    A hole is skipped in a copy, but deletes the destination in a move. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EditSchedule
open Objects
open Objects.ArrayEdit (Action Ops)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  base : IndexSearch.Methods S Q R
  allocate : ObjectId → Nat → Code S Q R ObjectId
  create : ObjectId → Nat → Objects.Value → Code S Q R Unit
  put : ObjectId → Key → Objects.Value → Code S Q R Unit
  erase : ObjectId → Key → Code S Q R Unit

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  base : IndexSearch.Models sys m.base ops.base
  allocate : ∀ i len, Implements sys (m.allocate i len) (fun h => ops.allocate h i len)
  create : ∀ i k v, Implements sys (m.create i k v) (fun h => ops.create h i k v)
  put : ∀ i k v, Implements sys (m.put i k v) (fun h => ops.put h i k v)
  erase : ∀ i k, Implements sys (m.erase i k) (fun h => ops.erase h i k)

variable {m : Methods S Q R} {ops : Ops S}

def action (m : Methods S Q R) : Action → Code S Q R Unit
  | .copy src dst i j => next (IndexSearch.probe m.base .indexOf src i) fun
    | none => .done (.normal ())
    | some v => m.create dst j v
  | .move src i j => next (IndexSearch.probe m.base .indexOf src i) fun
    | none => m.erase src (Assign.indexKey j)
    | some v => m.put src (Assign.indexKey j) v
  | .erase src i => m.erase src (Assign.indexKey i)
  | .put src i v => m.put src (Assign.indexKey i) v
  | .resize src n => m.put src Assign.lengthKey (ArrayCallback.indexValue n)

theorem action_iff (ok : Models sys m ops) (a) :
    Implements sys (action m a) (fun h => a.perform ops h) := by
  cases a with
  | erase src i => exact ok.erase src _
  | put src i v => exact ok.put src _ v
  | resize src _ => exact ok.put src _ _
  | copy src dst i j =>
    intro h out t
    refine chain
      (k := fun x => match x with
        | none => .done (.normal ())
        | some v => m.create dst j v)
      (g := fun x u => match x with
        | none => some (.normal (),u)
        | some v => ops.create u dst j v)
      (IndexSearch.probe_iff ok.base .indexOf src i) ?_
    intro hit
    cases hit with
    | none => exact Implements.done (Objects.Completion.normal ())
    | some v => exact ok.create dst j v
  | move src i j =>
    intro h out t
    let key := Assign.indexKey j
    refine chain
      (k := fun x => match x with
        | none => m.erase src key
        | some v => m.put src key v)
      (g := fun x u => match x with
        | none => ops.erase u src key
        | some v => ops.put u src key v)
      (IndexSearch.probe_iff ok.base .indexOf src i) ?_
    intro hit
    cases hit with
    | none => exact ok.erase src key
    | some v => exact ok.put src key v

end JsProof.Flow.EditSchedule

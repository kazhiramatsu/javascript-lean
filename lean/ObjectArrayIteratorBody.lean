import ObjectIteratorIndexedData

/-! ECMA-262 (2025) §§14.7.5 and 23.1.5.1. The successful synchronous
array-value projection reads done, then value, runs the iteration body
and resumes on its new heap. The final done result must be consumed.
There are no calls to return on this normal path. The body may allocate
or change data between iterations. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.ArrayBody
open Indexed (Layout World resume25 Step plain read pure_step)
open IteratorResult (doneKey valueKey)
variable {S : Type}

abbrev Action (S : Type) := Value → Heap S → Option (Heap S)

def finished (t : World S) (j : ObjectId) :=
  read t.heap j doneKey = some (.primitive (.flag true)) ∧ t.cursor.source = none

instance (t : World S) (j : ObjectId) : Decidable (finished t j) :=
  inferInstanceAs (Decidable (_ ∧ _))

def active (t : World S) (j : ObjectId) (x : Value) :=
  read t.heap j doneKey = some (.primitive (.flag false)) ∧ read t.heap j valueKey = some x

instance (t : World S) (j : ObjectId) (x : Value) : Decidable (active t j x) :=
  inferInstanceAs (Decidable (_ ∧ _))

def drain (p : Layout) (body : Action S) : List Value → World S → Option (World S)
  | [],w => do
    let (j,t) ← resume25 p w
    if finished t j then some t else none
  | x :: xs,w => do
    let (j,t) ← resume25 p w
    if active t j x then do
      let h ← body x t.heap
      drain p body xs {t with heap := h}
    else none

inductive Walk (p : Layout) (body : Action S) : List Value → World S → World S → Prop where
  | done : Step (plain p) w (j,t) → finished t j → Walk p body [] w t
  | next {t : World S} : Step (plain p) w (j,t) → active t j x → body x t.heap = some h →
      Walk p body xs {t with heap := h} z → Walk p body (x :: xs) w z

variable {body : Action S} {w t : World S}

theorem drained (ok : drain p body xs w = some t) : Walk p body xs w t := by
  induction xs generalizing w with
  | nil =>
    obtain ⟨⟨j,u⟩,called,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next stop => cases rest;exact .done (pure_step.mp called) stop
    next => cases rest
  | cons x xs ih =>
    obtain ⟨⟨j,u⟩,called,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next valid =>
      obtain ⟨_,performed,tail⟩ := Assign.bind_some_iff.mp rest
      exact .next (pure_step.mp called) valid performed (ih tail)
    next => cases rest

theorem Walk.run (ok : Walk p body xs w t) : drain p body xs w = some t := by
  induction ok with
  | done called stop =>
    rw [drain,pure_step.mpr called]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left stop]
  | next called valid performed _ ih =>
    rw [drain,pure_step.mpr called]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left valid,performed]
    exact ih

theorem drain_iff : drain p body xs w = some t ↔ Walk p body xs w t := ⟨drained,Walk.run⟩

theorem Walk.exhausted (ok : Walk p body xs w t) : t.cursor.source = none := by
  induction ok with
  | done _ stop => exact stop.2
  | next _ _ _ _ ih => exact ih

theorem Walk.unique (a : Walk p body xs w t) (b : Walk p body xs w u) :
    t = u := Option.some.inj (a.run.symm.trans b.run)

theorem reads (ok : active t j x) (call : Calls S) :
    Get call t.heap j doneKey (.object j) t.heap.nodes.length
      (.normal (.primitive (.flag false)),t.heap) ∧
    Get call t.heap j valueKey (.object j) t.heap.nodes.length (.normal x,t.heap) :=
  ⟨Indexed.get_data ok.1 call,Indexed.get_data ok.2 call⟩

end JsProof.Objects.Iteration.ArrayBody

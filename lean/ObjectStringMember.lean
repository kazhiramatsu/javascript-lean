import ObjectDefineOwn
import ObjectAssignPlan
import ObjectRules

/-! Creation in a literal and assignment through this use distinct
internal operations. A fresh data definition preserves the prototype,
every other own property and the relative order of earlier keys. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Member
variable {S : Type}
open Properties

inductive Mode where
  | literal
  | assignment
  deriving Lean.ToExpr

def fields (v : Value) := Fields.full (.fresh v)

def create (h : Heap S) (i : ObjectId) (k : Key) (v : Value) : Option (Heap S) := do
  let o ← h.node i
  if o.own k = none then
    let next ← define o k (fields v)
    return h.setNode i next
  else none

def Created (h : Heap S) (i : ObjectId) (k : Key) (v : Value) (t : Heap S) :=
  ∃ o next, h.node i = some o ∧ o.own k = none ∧ Applied o k (fields v) next ∧
    t = h.setNode i next

theorem create_iff {h : Heap S} :
    create h i k v = some t ↔ Created h i k v t := by
  unfold create
  constructor
  · intro ok
    obtain ⟨o,read,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next miss =>
      obtain ⟨n,hit,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨o,n,read,miss,define_iff.mp hit,rfl⟩
    next => cases rest
  · rintro ⟨o,n,read,miss,hit,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨o,read,?_⟩
    rw [ite_eq_left miss,define_iff.mpr hit]
    rfl

theorem frame {h : Heap S} (step : Created h i k v t) :
    ∃ o n, h.node i = some o ∧ t.node i = some n ∧ n.prototype = o.prototype ∧
      n.own k = some (.fresh v) ∧ n.creationOrder = o.creationOrder ++ [k] ∧
      (∀ q, q ≠ k → n.own q = o.own q) ∧ (∀ j, j ≠ i → t.node j = h.node j) ∧
      t.extra = h.extra := by
  obtain ⟨o,n,read,miss,hit,rfl⟩ := step
  refine ⟨o,n,read,Heap.node_setNode read _,hit.frame.1,?_,?_,hit.frame.2.2,
    fun _ ne => Heap.node_setNode_other _ ne _,rfl⟩
  · obtain ⟨_,_,eq⟩ := (Properties.create_iff miss).mp (define_iff.mpr hit)
    rw [← eq,fields,full_complete,Object.own_put]
  · rw [hit.ordered,miss]
    rfl

def write (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key) (v : Value) :
    Mode → Option (Heap S)
  | .literal => create h i k v
  | .assignment => do
    let (.normal true,t) ← set call h i k v (.object i) 3 | none
    return t

inductive Wrote (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key) (v : Value) :
    Mode → Heap S → Prop where
  | literal : Created h i k v t → Wrote call h i k v .literal t
  | assignment : Set call h i k v (.object i) 3 (.normal true,t) →
      Wrote call h i k v .assignment t

theorem write_iff {call : Calls S} :
    write call h i k v mode = some t ↔ Wrote call h i k v mode t := by
  constructor
  · intro ok
    cases mode with
    | literal => exact .literal (create_iff.mp ok)
    | assignment =>
      obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
      split at rest
      next => cases rest;exact .assignment (set_iff.mpr hit)
      next => cases rest
  · intro step
    cases step with
    | literal hit => exact create_iff.mpr hit
    | assignment step =>
      rw [write,set_iff.mp step]
      rfl

end JsProof.Objects.Strings.Member

import ObjectAssignPlan
import ObjectRules

/-! The observable part of MakeConstructor on an ordinary, unbound,
base constructor. A declaration creates the paired objects once.
Every new expression reads the current prototype before allocating.
Only object-valued prototypes and fall-through bodies are needed. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Factory
variable {S : Type}

structure Keys where
  prototype : Key
  constructor : Key

def functionNode (keys : Keys) (parent : ObjectId) : Object :=
  ({} : Object).put keys.prototype (.data (.object parent) true false false)

def prototypeNode (keys : Keys) (root fn : ObjectId) : Object :=
  ({prototype := some root} : Object).put keys.constructor (.data (.object fn) true false true)

def declare (keys : Keys) (root : ObjectId) (h : Heap S) : ObjectId × ObjectId × Heap S :=
  let (fn,t) := h.allocate (functionNode keys (h.nodes.length + 1))
  let (p,u) := t.allocate (prototypeNode keys root fn)
  (fn,p,u)

theorem linked {h : Heap S} (ok : declare keys root h = (fn,p,u)) :
    h.node fn = none ∧ fn ≠ p ∧ u.node fn = some (functionNode keys p) ∧
    u.node p = some (prototypeNode keys root fn) := by
  cases ok
  let o := functionNode keys (h.nodes.length + 1)
  have eq : (h.allocate o).1 + 1 = (h.allocate o).2.nodes.length := by
    change h.nodes.length + 1 = (h.nodes ++ [o]).length
    rw [List.length_append]
    rfl
  refine ⟨h.allocate_fresh o,?_,?_,Heap.node_allocate _ _⟩
  · change (h.allocate o).1 ≠ (h.allocate o).2.nodes.length
    rw [← eq]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  · change ((h.allocate o).2.allocate _).2.node (h.allocate o).1 =
      some (functionNode keys (h.allocate o).2.nodes.length)
    rw [← eq]
    exact Heap.allocate_preserves (h.node_allocate o) _

def read (call : Calls S) (keys : Keys) (h : Heap S) (fn : ObjectId) :
    Option (ObjectId × Heap S) := do
  let (.normal (.object p),t) ← get call h fn keys.prototype (.object fn) 3 | none
  return (p,t)

def Read (call : Calls S) (keys : Keys) (h : Heap S) (fn p : ObjectId) (t : Heap S) :=
  Get call h fn keys.prototype (.object fn) 3 (.normal (.object p),t)

theorem read_iff {call : Calls S} :
    read call keys h fn = some (p,t) ↔ Read call keys h fn p t := by
  constructor
  · intro ok
    obtain ⟨out,hit,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next => cases done;exact get_iff.mpr hit
    next => cases done
  · intro hit
    rw [read,get_iff.mp hit]
    rfl

theorem initial {h : Heap S} (ok : declare keys root h = (fn,p,u)) (call : Calls S) :
    Read call keys u fn p u := by
  have found := (linked ok).2.2.1
  refine ⟨some ⟨fn,.data (.object p) true false false⟩,.own found ?_,.data⟩
  exact Object.own_put {} _ _

theorem back_reference {h : Heap S} (ok : declare keys root h = (fn,p,u)) (call : Calls S) :
    Get call u p keys.constructor (.object p) 3 (.normal (.object fn),u) := by
  have found := (linked ok).2.2.2
  exact ⟨some ⟨p,.data (.object fn) true false true⟩,
    .own found (Object.own_put {prototype := some root} _ _),.data⟩

def instanceNode (p : ObjectId) : Object := {prototype := some p}

def enter (call : Calls S) (keys : Keys) (h : Heap S) (fn : ObjectId) :
    Option (ObjectId × Heap S) := do
  let (p,t) ← read call keys h fn
  return t.allocate (instanceNode p)

def Entered (call : Calls S) (keys : Keys) (h : Heap S) (fn i : ObjectId) (u : Heap S) :=
  ∃ p t, Read call keys h fn p t ∧ t.allocate (instanceNode p) = (i,u) ∧
    t.node i = none ∧ u.node i = some (instanceNode p)

theorem enter_iff {call : Calls S} :
    enter call keys h fn = some (i,u) ↔ Entered call keys h fn i u := by
  constructor
  · intro ok
    obtain ⟨⟨p,t⟩,read,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨p,t,read_iff.mp read,rfl,t.allocate_fresh (instanceNode p),t.node_allocate _⟩
  · rintro ⟨p,t,hit,eq,_⟩
    rw [enter,read_iff.mpr hit]
    exact congrArg some eq

end JsProof.Objects.Strings.Factory

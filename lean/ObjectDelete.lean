import ObjectCompoundProperty

/-!
ECMA-262 2025 §§10.1.10 and 13.5.1.2. Ordinary [[Delete]] never
reads a value or invokes an own accessor. Strict failure is applied by
the operator after the internal operation has returned its status.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Deletion
open Values

variable {S : Type}

def remove (h : Heap S) (id : ObjectId) (k : Key) : Option (Outcome S Bool) := do
  let o ← h.node id
  match o.own k with
  | none => return (.normal true,h)
  | some d =>
    if d.configurable then return (.normal true,h.setNode id (o.erase k))
    return (.normal false,h)

inductive Removed (h : Heap S) (id : ObjectId) (k : Key) : Outcome S Bool → Prop where
  | missing : h.node id = some o → o.own k = none → Removed h id k (.normal true,h)
  | locked : h.node id = some o → o.own k = some d → d.configurable = false →
      Removed h id k (.normal false,h)
  | erase : h.node id = some o → o.own k = some d → d.configurable = true →
      Removed h id k (.normal true,h.setNode id (o.erase k))

def enforce (strict : Bool) : Outcome S Bool → Outcome S Bool
  | (.normal false,h) => (if strict then .typeError else .normal false,h)
  | result => result

variable {h t : Heap S} {id other : ObjectId} {k q : Key} {out : Outcome S Bool}

theorem remove_iff : remove h id k = some out ↔ Removed h id k out := by
  constructor
  · intro ok
    unfold remove at ok
    obtain ⟨o,node,ok⟩ := Assign.bind_some_iff.mp ok
    cases own : o.own k with
    | none =>
      rw [own] at ok; cases ok
      exact .missing node own
    | some d =>
      rw [own] at ok
      dsimp only at ok
      cases flag : d.configurable with
      | false => rw [flag] at ok; cases ok; exact .locked node own flag
      | true => rw [flag] at ok; cases ok; exact .erase node own flag
  · intro ok
    unfold remove
    cases ok with
    | missing node own => refine Assign.bind_some_iff.mpr ⟨_,node,?_⟩;rw [own];rfl
    | locked node own flag | erase node own flag =>
      refine Assign.bind_some_iff.mpr ⟨_,node,?_⟩
      rw [own]
      dsimp only
      rw [flag]
      rfl

theorem Removed.frame (ok : Removed h id k out) (ne : other ≠ id) :
    out.2.node other = h.node other ∧ out.2.extra = h.extra := by
  cases ok with
  | missing | locked => exact ⟨rfl,rfl⟩
  | erase => exact ⟨Heap.node_setNode_other _ ne _,rfl⟩

theorem Removed.gone (ok : Removed h id k (.normal true,t)) :
    ∃ before after, h.node id = some before ∧ t.node id = some after ∧
      after.own k = none ∧ after.prototype = before.prototype ∧
      after.extensible = before.extensible ∧ ∀ q, q ≠ k → after.own q = before.own q := by
  cases ok with
  | missing node absent => exact ⟨_,_,node,node,absent,rfl,rfl,fun _ _ => rfl⟩
  | erase node _ _ =>
    exact ⟨_,_,node,Heap.node_setNode node _,Object.own_erase ..,rfl,rfl,
      fun _ ne => Object.own_erase_other _ ne⟩

theorem Removed.denied (ok : Removed h id k (.normal false,t)) :
    t = h ∧ ∃ o d, h.node id = some o ∧ o.own k = some d ∧ d.configurable = false := by
  cases ok with
  | locked node own flag => exact ⟨rfl,_,_,node,own,flag⟩

theorem locked_status {o : Object} {d : Descriptor} (node : h.node id = some o)
    (slot : o.own k = some d) (locked : d.configurable = false) :
    (remove h id k).map (enforce false) = some (.normal false,h) ∧
    (remove h id k).map (enforce true) = some (.typeError,h) := by
  rw [remove_iff.mpr (.locked node slot locked)]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Deletion

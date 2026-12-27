import ObjectCreateApply

/-!
ECMA-262 (2025) §20.1.2.2, after the prototype check. Only absent
properties or an already evaluated ordinary properties object enter
this operation. The untrusted caller supplies the heap and the callbacks.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Creation
open Properties Lineage

variable {S : Type} {h : Heap S} {hooks : Hooks S} {p : Option ObjectId}
  {source : Option ObjectId} {out : Outcome S Value}

def blank (p : Option ObjectId) : Object := {prototype := p}

def start (h : Heap S) (p : Option ObjectId) := (h.allocate (blank p)).2

def run (hooks : Hooks S) (h : Heap S) (p : Option ObjectId) :
    Option ObjectId → Option (Outcome S Value)
  | none => some (.normal (.object h.nodes.length),start h p)
  | some src =>
    (h.node src).bind fun props =>
      if props.ownKeys.Nodup then
        defineProperties hooks (start h p) (start h p).nodes.length h.nodes.length src
      else none

inductive Creates (hooks : Hooks S) (h : Heap S) (p : Option ObjectId) :
    Option ObjectId → Outcome S Value → Prop where
  | empty : Creates hooks h p none (.normal (.object h.nodes.length),start h p)
  | many {src : ObjectId} {props : Object} {out : Outcome S Value} :
      h.node src = some props → props.ownKeys.Nodup →
      DefinesMany hooks (start h p) (start h p).nodes.length h.nodes.length src out →
      Creates hooks h p (some src) out

theorem run_iff : run hooks h p source = some out ↔ Creates hooks h p source out := by
  constructor
  · intro ok
    cases source with
    | none => cases ok; exact .empty
    | some src =>
      rw [run,Assign.bind_some_iff] at ok
      obtain ⟨props,node,done⟩ := ok
      split at done
      · exact .many node (by assumption) (defineProperties_iff.mp done)
      · cases done
  · intro model
    cases model with
    | empty => rfl
    | many node unique ran =>
      rw [run,node,Option.bind_some,ite_eq_left unique]
      exact ran.run

def Result (h : Heap S) (p : Option ObjectId) (out : Outcome S Value) : Prop :=
  Kept h out.2 ∧
    match out.1 with
    | .normal v => v = .object h.nodes.length ∧
      ∃ after ds, out.2.node h.nodes.length = some after ∧ AppliedAll (blank p) after ds
    | _ => out.2.node h.nodes.length = some (blank p)

theorem Creates.result (stable : Stable hooks) (model : Creates hooks h p source out) :
    Result h p out := by
  have alloc : Kept h (start h p) := fun _ _ node => Heap.allocate_preserves node _
  have fresh : (start h p).node h.nodes.length = some (blank p) := h.node_allocate _
  cases model with
  | empty =>
    exact ⟨alloc,rfl,blank p,[],fresh,rfl,rfl,rfl,(fun _ bad => by cases bad),fun _ _ => rfl⟩
  | many node unique many =>
    cases many with
    | error _ scan | abrupt _ scan =>
      have kept := collection_kept stable scan
      exact ⟨chain alloc kept,kept _ _ fresh⟩
    | ready found scan writes =>
      cases Option.some.inj ((alloc _ _ node).symm.trans found)
      have frame := collection_kept stable scan
      have intact := frame _ _ fresh
      obtain ⟨order,valid⟩ := scan.order rfl
      obtain ⟨normal,after,final,all⟩ := writes_private intact rfl (unique.sublist order)
        valid (fun _ _ => rfl) writes
      constructor
      · intro j old oldNode
        have ne : j ≠ h.nodes.length := Nat.ne_of_lt (Heap.node_lt oldNode)
        exact (writes.frame.2 j ne).trans (frame _ _ (alloc _ _ oldNode))
      · rw [normal]
        exact ⟨rfl,after,_,final,all⟩

theorem Creates.before_writes {result : Completion Value} {s : Heap S}
    (stable : Stable hooks) (model : Creates hooks h p source (result,s))
    (failed : ∀ v, result ≠ .normal v) :
    Kept h s ∧ s.node h.nodes.length = some (blank p) ∧
      ∃ i props, source = some i ∧ h.node i = some props ∧
      Collects hooks (start h p).nodes.length i (start h p) props.ownKeys
        (result.map (fun _ => []),s) := by
  have shape := model.result stable
  cases model with
  | empty => exact False.elim (failed _ rfl)
  | @many src props _ node unique many =>
    have alloc : (start h p).node src = some props := Heap.allocate_preserves node _
    cases many with
    | error found scan | abrupt found scan =>
      cases Option.some.inj (alloc.symm.trans found)
      exact ⟨shape.1,shape.2,src,props,rfl,node,scan⟩
    | ready found scan writes =>
      have fresh : (start h p).node h.nodes.length = some (blank p) := h.node_allocate _
      cases Option.some.inj (alloc.symm.trans found)
      have intact := collection_kept stable scan _ _ fresh
      obtain ⟨order,valid⟩ := scan.order rfl
      have good := writes_private intact rfl (unique.sublist order) valid (fun _ _ => rfl) writes
      exact False.elim (failed _ good.1)

end JsProof.Objects.Creation

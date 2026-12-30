import ObjectIteratorIndexedDrain

/-! A checked list of expected dense values does not bypass iteration.
At each step read done, then value on a live result, execute the body,
then resume the same cursor on the resulting heap. A final done request
is mandatory. Only normal body completions can discharge this rule. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Indexed
open IteratorResult (doneKey valueKey)
variable {S : Type}

abbrev Action (S : Type) := Heap S → Value → Option (Heap S)

def walk (ops : Ops S) (act : Action S) : List Value → World S → Option (Heap S)
  | [],w => do
    let (j,t) ← next ops w
    let .primitive (.flag true) ← read t.heap j doneKey | none
    return t.heap
  | v :: vs,w => do
    let (j,t) ← next ops w
    let .primitive (.flag false) ← read t.heap j doneKey | none
    let observed ← read t.heap j valueKey
    guard (decide (observed = v))
    let h ← act t.heap observed
    walk ops act vs {t with heap := h}

inductive Walk (ops : Ops S) (event : Heap S → Value → Heap S → Prop) :
    List Value → World S → Heap S → Prop where
  | stop : Step ops w (j,t) →
      read t.heap j doneKey = some (.primitive (.flag true)) → Walk ops event [] w t.heap
  | more : Step ops w (j,t) → read t.heap j doneKey = some (.primitive (.flag false)) →
      read t.heap j valueKey = some v → event t.heap v h →
      Walk ops event vs {t with heap := h} endState → Walk ops event (v :: vs) w endState

theorem walked {ops : Ops S} {act : Action S} {event : Heap S → Value → Heap S → Prop}
    (effects : ∀ {h v t}, act h v = some t → event h v t)
    (ok : walk ops act vs w = some z) :
    Walk ops event vs w z := by
  induction vs generalizing w with
  | nil =>
    obtain ⟨⟨j,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨value,done,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next => cases rest;exact .stop (step_iff.mp hit) done
    next => cases rest
  | cons v vs ih =>
    obtain ⟨⟨j,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨value,live,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next =>
      obtain ⟨x,got,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,check,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨u,ran,tail⟩ := Assign.bind_some_iff.mp rest
      unfold guard at check
      split at check
      next equal =>
        have eq := of_decide_eq_true equal
        subst x
        exact .more (step_iff.mp hit) live got (effects ran) (ih tail)
      next => cases check
    next => cases rest

end JsProof.Objects.Iteration.Indexed

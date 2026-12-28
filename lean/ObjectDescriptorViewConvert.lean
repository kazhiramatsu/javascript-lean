import ObjectDescriptorView

/-! The simulation holds for any order of the six fields and every
initial set of descriptor attributes. It therefore applies to the
standard conversion order including mixed-field errors and exceptions. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Properties.View
variable {A B : Type} {a : Hooks A} {b : Hooks B} {R : Rel A B}
  {h u : Heap A} {t : Heap B}

theorem fetched (sim : Preserves a b R) (ok : R h t)
    (seen : Fetch a i n h d f (c,u)) :
    ∃ v, Fetch b i n t d f (c,v) ∧ R u v := by
  generalize pair : (c,u) = w at seen
  cases seen with
  | skip missing => cases pair; exact ⟨_,.skip (lookup (sim.nodes ok) missing),ok⟩
  | @read hit result present action =>
    obtain ⟨x,p⟩ := result
    obtain ⟨v,taken,post⟩ := read sim ok action
    obtain ⟨q,left,right⟩ := consumed sim post f d x
    rw [left] at pair
    cases pair
    exact ⟨v,right ▸ Fetch.read (lookup (sim.nodes ok) present) taken,post⟩

theorem finish_both (h : Heap A) (t : Heap B) (d : Fields) :
    ∃ c, finish d h = (c,h) ∧ finish d t = (c,t) := by
  cases choice : d.valid with
  | true => exact ⟨.normal d,by rw [finish,ite_eq_left choice],by rw [finish,ite_eq_left choice]⟩
  | false => exact ⟨.typeError,by rw [finish,choice];rfl,by rw [finish,choice];rfl⟩

theorem converted (sim : Preserves a b R) (ok : R h t)
    (seen : Converts a i n h d fs (c,u)) :
    ∃ v, Converts b i n t d fs (c,v) ∧ R u v := by
  induction fs generalizing h t d with
  | nil =>
    have endState := seen.run
    rw [convert] at endState
    obtain ⟨_,e,g⟩ := finish_both h t d
    rw [e] at endState
    cases endState
    exact ⟨t,g ▸ Converts.done,ok⟩
  | cons f fs ih =>
    cases seen with
    | next first rest =>
      obtain ⟨_,hit,moved⟩ := fetched sim ok first
      obtain ⟨_,ran,done⟩ := ih moved rest
      exact ⟨_,.next hit ran,done⟩
    | invalid invalid =>
      obtain ⟨v,copy,post⟩ := fetched sim ok invalid
      exact ⟨v,.invalid copy,post⟩
    | abrupt raised =>
      obtain ⟨v,copy,post⟩ := fetched sim ok raised
      exact ⟨v,.abrupt copy,post⟩

theorem to_descriptor (sim : Preserves a b R) (ok : R h t)
    (checked : toDescriptor a h n x = some (c,u)) :
    ∃ v, toDescriptor b t n x = some (c,v) ∧ R u v := by
  cases x with
  | primitive | symbol => cases checked;exact ⟨t,rfl,ok⟩
  | object i =>
    obtain ⟨_,copy,post⟩ := converted sim ok (convert_iff.mp checked)
    exact ⟨_,copy.run,post⟩

end JsProof.Objects.Properties.View

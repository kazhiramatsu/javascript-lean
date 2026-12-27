import ObjectArrayCallback

/-! Observable callback events have a concrete invocation witness, and
visits terminate at either the captured endpoint or a single terminal
step. The result of map carries the value after the callback. Filter
copies the prior input value, even if the callback mutated the source. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayCallback

variable {S : Type}

inductive Prefix (q : Loop S) :
    Heap S → Progress → Nat → Heap S → Progress → Nat → Prop where
  | empty : Prefix q h s p h s p
  | more : p < q.length → q.tick h s p = some step → nextStep step.result = .advance u →
      Prefix q step.heap u (p+1) t final last → Prefix q h s p t final last

variable {q : Loop S} {h t : Heap S} {s : Progress} {p k i : Nat}
  {step : Tick S} {out : Trail S} {event : Event} {call : Invocation} {x v : Value}

theorem Visits.split (steps : Visits q h s p out) :
    ∃ prior state last, Prefix q h s p prior state last ∧
      ((¬ last < q.length) ∧ prior = out.heap ∧ out.result = q.finish state ∨
      last < q.length ∧ ∃ tick, q.tick prior state last = some tick ∧
        nextStep tick.result = .finish out.result ∧ tick.heap = out.heap) := by
  induction steps with
  | done finished => exact ⟨_,_,_,.empty,.inl ⟨finished,rfl,rfl⟩⟩
  | stop valid tick endAt => exact ⟨_,_,_,.empty,.inr ⟨valid,_,tick,endAt,rfl⟩⟩
  | more valid tick advanced _ ih =>
    obtain ⟨prior,state,last,path,endAt⟩ := ih
    exact ⟨prior,state,last,.more valid tick advanced path,endAt⟩

theorem Visits.locate (steps : Visits q h s p out) (logged : event ∈ out.events) :
    ∃ prior state pos tick, Prefix q h s p prior state pos ∧ pos < q.length ∧
      q.tick prior state pos = some tick ∧ tick.event = event := by
  induction steps with
  | done => cases logged
  | stop valid observed _ =>
    exact ⟨_,_,_,_,.empty,valid,observed,(List.mem_singleton.mp logged).symm⟩
  | more valid observed advanced _ ih =>
    rcases List.mem_cons.mp logged with first|later
    · exact ⟨_,_,_,_,.empty,valid,observed,first.symm⟩
    · obtain ⟨prior,state,pos,tick,path,inside,ran,same⟩ := ih later
      exact ⟨prior,state,pos,tick,.more valid observed advanced path,inside,ran,same⟩

theorem actual_invocation (ok : q.tick h s p = some step) (called : step.event.call = some call) :
    ∃ x prior result, q.probe h step.event.index = some (.normal (some x),prior) ∧
      q.callFor s step.event.index x = some call ∧ q.ops.invoke prior call = some result ∧
      Outcome.bind result (fun v t => q.result t s step.event.index x v) =
        some (step.result,step.heap) := by
  obtain ⟨⟨slot,prior⟩,read,ran,ev⟩ := tick_iff.mp ok
  rw [ev] at called
  rw [tick_index ok]
  cases slot with
  | normal elem =>
    cases elem with
    | none => cases called
    | some x =>
      change q.callFor s (q.window.index p) x = some call at called
      change q.present prior s (q.window.index p) x = _ at ran
      rw [Loop.present,called] at ran
      obtain ⟨result,invoked,after⟩ := Assign.bind_some_iff.mp ran
      exact ⟨x,prior,result,read,called,invoked,after⟩
  | _ => cases called

theorem Visits.called (steps : Visits q h s p out) (logged : event ∈ out.events)
    (called : event.call = some call) :
    ∃ prior result, q.ops.invoke prior call = some result := by
  obtain ⟨_,_,_,tick,_,_,ran,rfl⟩ := steps.locate logged
  obtain ⟨_,prior,result,_,_,invoked,_⟩ := actual_invocation ran called
  exact ⟨prior,result,invoked⟩

theorem mapped (method : q.method = .map) (target : q.target = some i) :
    q.result h s k x v = (q.ops.create h i k v).map (Outcome.map fun _ => .more s) := by
  unfold Loop.result
  rw [method]
  dsimp only
  rw [Loop.store,target]
  rfl

theorem selected (method : q.method = .filter) (target : q.target = some i)
    (yes : truth v = true) :
    q.result h s k x v = (q.ops.create h i s.outputIndex x).map
      (Outcome.map fun _ => .more {s with outputIndex := s.outputIndex+1}) := by
  unfold Loop.result
  rw [method]
  dsimp only
  rw [ite_eq_left yes,Loop.store,target]
  rfl

theorem rejected (method : q.method = .filter) (no : truth v = false) :
    q.result h s k x v = some (.normal (.more s),h) := by
  unfold Loop.result
  rw [method]
  dsimp only
  rw [no]
  rfl

theorem counterexample (method : q.method = .every) (no : truth v = false) :
    q.result h s k x v = some (.normal (.stop (boolean false)),h) := by
  unfold Loop.result
  rw [method]
  dsimp only
  rw [no]
  rfl

theorem witness (method : q.method = .someOf) (yes : truth v = true) :
    q.result h s k x v = some (.normal (.stop (boolean true)),h) := by
  unfold Loop.result
  rw [method]
  dsimp only
  rw [yes]
  rfl

theorem ignored (method : q.method = .forEach) :
    q.result h s k x v = some (.normal (.more s),h) := by
  unfold Loop.result
  rw [method]

theorem accumulated (fold : q.method.folds = true) :
    q.result h s k x v = some (.normal (.more {s with accumulator := some v}),h) := by
  unfold Loop.result
  cases eq : q.method <;> rw [eq] at fold <;> cases fold <;> rfl

end JsProof.Objects.ArrayCallback

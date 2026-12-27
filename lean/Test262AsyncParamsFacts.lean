import Test262AsyncParamsObservable
import Test262AsyncParamsCompletion

/-! Common observations in the synchronous and asynchronous profiles. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams

def Satisfied (p : Program) (e : Evaluation) : Prop :=
  (p.stage e.bound).count = p.expectedCount ∧
  ∀ item ∈ p.effects, item.1.actual p e.bound.world = item.2

def checkEffects (p : Program) (e : Evaluation) :=
  countOK p e && observed p e

theorem checkEffects_iff {p : Program} {e : Evaluation}
    (accepted : p.valid = true) (computed : evaluate p = some e) :
    checkEffects p e = true ↔ Satisfied p e := by
  rw [checkEffects,Bool.and_eq_true,count_iff accepted,observed_iff accepted computed]
  rfl

structure Facts (p : Program) (e : Evaluation) : Prop where
  computed : evaluate p = some e
  inputs : arguments p.globals p.args = .ok e.inputs
  binding : Instantiates p.globals p.definition.names {} p.definition.params e.inputs e.bound
  uniqueNames : p.definition.names.Nodup
  paired : ∃ tail, pairs p.definition.params e.inputs = e.bound.history.map Attempt.pair ++ tail ∧
    (e.bound.fault = none → tail = [])
  assignments : e.bound.world.assigned = (e.bound.history.filterMap Attempt.binding).reverse
  sideEffects : e.bound.world.writes = e.bound.history.filterMap Attempt.increment
  exactCount : ∀ x, hits x e.bound.world.writes ≤ 2^53
  faults : e.bound.history.filterMap Attempt.raised = e.bound.fault.toList
  stopped : ∀ f, e.bound.fault = some f →
    ∃ before last, e.bound.history = before ++ [last] ∧ last.answer = .error f
  length : AsyncParams.length p.form p.definition.params = some (number (arity p.definition.params))
  checked : Satisfied p e
  entry : (p.stage e.bound).entered = true ↔
    e.bound.fault = none ∧ (p.form.generator = false ∨ p.isAsync = true)

theorem facts {p : Program} {e : Evaluation}
    (valid : p.valid = true) (computed : evaluate p = some e) (satisfied : Satisfied p e) :
    Facts p e := by
  obtain ⟨size,names⟩ := valid_names valid
  obtain ⟨args,run⟩ := (evaluation_iff p e).mp computed
  have assigned := run.assigned
  change _ = _ ++ [] at assigned
  rw [List.append_nil] at assigned
  exact ⟨computed,args,run,names,run.paired,assigned,run.written,run.precise size,run.faults,
    fun _ => run.stopped,read_length _ _,satisfied,entered_iff _ _⟩

theorem all_evaluations {p : Program} (valid : p.valid = true) :
    ∃ e, evaluate p = some e ∧ (checkEffects p e = true ↔ Facts p e) := by
  obtain ⟨e,ran⟩ := evaluation_exists valid
  refine ⟨e,ran,?_⟩
  rw [checkEffects_iff valid ran]
  exact ⟨facts valid ran,fun h => h.checked⟩

theorem source_accepts {ts : Tokens} {p : Program} (body : readProgram ts = some p) :
    p.valid = true := (readProgram_iff.mp body).2

end JsProof.Test262.AsyncParams

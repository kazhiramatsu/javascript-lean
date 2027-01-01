import FlowClassTrapValidate

/-! Validate against the target after returning from the trap.
    Both successful and failing validations preserve that target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyEffects.EffectsFlow
open Objects
open GeneratorMeta (V key str num flag)
open Values (Text)
open Flow.Linear (effect machine sequence fetch insist isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def perform (op : Operation) : Code ResultValue :=
  .read fun s =>
  (trap op).bind fun raw => checkResult s.strict op raw

theorem performed (op s) :
    effect (perform op) s = invoke s op := by
  rw [perform,effect,sequence,trap_effect,invoke]
  cases call s op with
  | none => rfl
  | some pair =>
    rcases pair with ⟨raw,t⟩
    have ok := checked s.strict op raw t
    unfold Reads at ok
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ok]
    cases validate s.strict t.target op raw <;> rfl

theorem invoked {op s result t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (perform op) s)
      (Flow.VM.start (.done result) t) ↔ Invokes s op (result,t) := by
  rw [Flow.Linear.trace_iff,performed,invoke_iff]

theorem post_trap {op s result t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (perform op) s)
      (Flow.VM.start (.done result) t) ↔
      ∃ raw, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (trap op) s)
        (Flow.VM.start (.done raw) t) ∧
        validate s.strict t.target op raw = some result := by
  rw [invoked]
  constructor
  · intro ok
    cases ok with
    | after first final => exact ⟨_,called.mpr first,final⟩
  · rintro ⟨raw,first,final⟩
    exact .after (called.mp first) final

theorem false_set {s t : World} {k v}
    (failed : Called s (.set k v false) (.scalar (flag false),t)) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (perform (.set k v true)) s)
      (Flow.VM.start (.done (truth false)) t) ∧
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (perform (.set k v false)) s)
      (Flow.VM.start (.done (if s.strict then .typeError else returned v)) t) := by
  have same : Called s (.set k v true) (.scalar (flag false),t) := by
    cases failed with
    | trap a b c =>
      refine .trap a ?_ ?_
      · cases h : s.plan.trap.before <;> rw [h] at b <;> exact b
      · cases h : s.plan.trap.reply <;> rw [h] at c <;> exact c
  refine ⟨invoked.mpr (.after same rfl),invoked.mpr (.after failed ?_)⟩
  cases s.strict <;> rfl

end JsProof.Test262.ProxyEffects.EffectsFlow

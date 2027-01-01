import FlowClassBoxStep
import Test262ObjectBoxEffects

/-! Link different VM commands. Calling Object on an array keeps its
    identity. A later push through any alias becomes immediately visible
    through all the other bindings without replacing any of them. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)

theorem alias {mode i h v t}
    (standard : Boxing.Standard mode)
    (done : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (applyBox mode (.object i)) h)
      (Flow.VM.start (.done v) t)) :
    v = .object i ∧ h.nodes = t.nodes ∧ t.extra.locals = h.extra.locals :=
  (applied.mp done).alias standard

theorem nullish_only {v h t}
    (done : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (conversion .valueOf v) h)
      (Flow.VM.start (.done .typeError) t)) :
    (v = .undef ∨ v = .primitive .null) ∧
      t = ObjectBox.record h (.convert .valueOf v .typeError) :=
  (conversion_iff.mp done).failed

theorem push_alias {x v h t}
    (ran : Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (instruction (.push x v)) h) (Flow.VM.start (.done ()) t)) :
    ∃ i n old updated, lookup h x = some (.object i) ∧ h.node i = some old ∧
      Arrays.lengthOf old = some (n,true) ∧ t.node i = some updated ∧
      Arrays.lengthOf updated = some (n+1,true) ∧
      ∀ y, lookup h y = some (.object i) →
      Flow.VM.Trace Flow.Linear.expansion
        (Flow.VM.start (expression (.inspect (.lookup (Assign.indexKey n)) (.binding y))) t)
        (Flow.VM.start (.done v) t) := by
  obtain ⟨i,n,old,updated,a,b,c,d,e,f,same⟩ := (stepped.mp ran).alias_write
  refine ⟨i,n,old,updated,a,b,c,d,f,?_⟩
  intro y key
  rw [Flow.Linear.trace_iff,expression,sequence,expression_effect,evaluate,same,key]
  dsimp only [Option.bind_eq_bind,Option.bind_some,pure]
  change effect (direct i _) t = _
  rw [direct_effect,own,d]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [e]
  rfl

end JsProof.Test262.ObjectBox.BoxFlow

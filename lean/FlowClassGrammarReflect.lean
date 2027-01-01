import FlowClassGrammarObserve

/-! Recover the executable observation sequence from its relational
    derivation. This is needed by clients that retain both the
    command trace and the executable result in their contract. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.GrammarFlow
open Values Objects ClassFlow Grammar

variable {s t : Store}

theorem verify_result {name k w} (ok : Verified s name k w t) :
    probe s name k w = some t := by
  obtain ⟨cls,clsRead,info⟩ := ok
  rw [probe,clsRead]
  cases info with
  | method trial probes =>
    rename_i old test
    obtain ⟨obj,_,_,_,node,found,_⟩ := probes PropertyFlow.hostile
    have same :=
      (PropertyFlow.exercise_iff (WithProperties.trip_probe PropertyFlow.hostile node found test)).mp
        ((PropertyFlow.exercise_iff (probes PropertyFlow.hostile)).mpr rfl)
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [node]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [found]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [trial,← same]
    rfl
  | accessor node found _ deleted _ _ =>
    have same := (Properties.delete_present node found rfl).1
    rw [deleted] at same
    cases same
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [node]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [found]
    rfl

theorem observe_result {a event} (ok : Observed s a event t) : Grammar.observe s a = some (event,t) := by
  cases ok with
  | own target node found _ =>
    rw [Grammar.observe,target]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [node]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [found]
    rfl
  | equal first second same =>
    rw [Grammar.observe,first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [second]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left (same_iff.mpr same)]
    rfl
  | verify checked =>
    rw [Grammar.observe,verify_result checked]
    rfl

theorem checks_iff {xs log} :
    runChecks s xs = some (log,t) ↔ Checked s xs log t := by
  refine ⟨checked,fun ok => ?_⟩
  induction ok with
  | done => rfl
  | next first _ ih =>
    rw [runChecks,observe_result first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ih]
    rfl

theorem evaluated_iff {xs log} :
    Evaluates s xs log t ↔ runChecks s xs = some (log,t) :=
  Flow.VM.execution_iff.trans (sequence_iff.trans checks_iff.symm)

end JsProof.Test262.Classes.GrammarFlow

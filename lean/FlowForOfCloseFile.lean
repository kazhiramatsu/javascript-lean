import FlowForOfCloseProgram

/-!
The operational explanation distinguishes a failing pull, with no
head assignment or close, from an abrupt transfer after a yielded item.
The closing trace starts in the post-body state, including failed checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfCloseComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Pull Scalar ReturnMethod ReturnResult Final)
open ForOfComposition (Closing Implements Actions Models Execution execution_iff)
open ForOf.Close (Lookup Producer Next Event Probe Seen CleanupFor)
variable {s t : World} {p : Program} {r : Final World}


theorem failed {e : ForOf.Fault} (ran : Trace (evaluate p) () r ()) (error : r.why = .protocol e) :
    r.exit = .raised e ∧ Trace (pull p.producer) p.start (.failed e) r.state := by
  obtain ⟨exit,hit⟩ := ForOf.Close.failure_before_body ((evaluated _ _).mp ran) error
  exact ⟨exit,trace_iff.mpr ((pull_eq _ _).trans (congrArg some hit))⟩

theorem closing {pending : Exit} (ran : Trace (evaluate p) () r ())
    (stop : r.why = .closed pending) :
    ∃ x t e u, Trace (pull p.producer) p.start (.item x) t ∧ Trace (body p x) t e u ∧
      e.continues [] = false ∧ pending = e.fill (some .undef) ∧
      Trace (ForOfComposition.close (hooks p.producer) pending) u r.exit r.state := by
  obtain ⟨x,t,e,u,next,done,quit,fill,closed⟩ :=
    ForOf.Close.closed_after_body ((evaluated _ _).mp ran) stop
  exact ⟨x,t,e,u,trace_iff.mpr ((pull_eq _ _).trans (congrArg some next)),
    trace_iff.mpr ((body_eq _ _ _).trans (congrArg some done)),quit,fill,close_iff.mpr closed⟩

theorem checked {strict source} (ok : ForOfComposition.Pass profile strict source) :
    ∃ ts p r, LexedWith ForOf.lexAll strict source ts ∧ ForOf.Close.read ts = some p ∧
      Trace (evaluate p) () r () ∧ Execution (machine p) [] 1 .undef p.start r ∧
      Trace (observe p r) () () () ∧ p.scope.accepts r.exit.finish = true ∧ p.post ≠ [] ∧
      (∀ x ∈ p.checks r, (Completions.Scalar.num x.actual).datum =
        (Completions.Scalar.num x.probe.expected).datum) := by
  obtain ⟨ts,p,lexed,parsed,success⟩ := ok
  obtain ⟨r,ran,obs⟩ := ForOfComposition.observations.mp success
  have exec := (ForOf.Close.prepared ((evaluated _ _).mp ran)).2
  exact ⟨ts,p,r,lexed,parsed,ran,(execution_iff (model p)).mpr exec,
    obs,ForOf.Close.accepts_all ((observed _ _).mp obs)⟩

end JsProof.Test262.ForOfCloseComposition

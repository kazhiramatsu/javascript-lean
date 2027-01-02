import FlowEvalSyntaxObserve
import FlowClassEvents
import Test262EvalSyntaxSequence

/-!
All attempts in a script share a heap. A cut preserves the state,
the order of events and the identities of errors on both sides.
No length or disjointness check is supplied by the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSyntaxComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalSyntax (State Shell Counter Event Candidate)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {caller : Bool} {e : Event} {k : Counter} {p : EvalSyntax.Task}
  {prog : EvalSyntax.Program} {tasks xs ys : List EvalSyntax.Task} {es : List Event}


def run := Flow.Events.compile step

theorem append : Trace (run (xs ++ ys)) s es t ↔
    ∃ first u last, Trace (run xs) s first u ∧ Trace (run ys) u last t ∧ es = first ++ last :=
  Flow.Events.trace_append

theorem run_iff (caller : Bool) :
    Trace (run tasks) s es t ↔ EvalSyntax.Sequence caller s tasks es t := by
  constructor
  · induction tasks generalizing s es with
    | nil =>
      intro empty
      obtain ⟨rfl,rfl⟩ := done_iff.mp empty
      exact .done
    | cons p tasks ih =>
      intro trace
      obtain ⟨e,u,tail,one,rest,rfl⟩ := Flow.Events.cons.mp (Flow.VM.execution_iff.mp trace)
      exact .more ((step_iff caller).mp (Flow.VM.execution_iff.mpr one))
        (ih (Flow.VM.execution_iff.mpr rest))
  · intro seq
    induction seq with
    | done => exact done_iff.mpr ⟨rfl,rfl⟩
    | more one _ ih =>
      exact Flow.VM.execution_iff.mpr (Flow.Events.cons.mpr
        ⟨_,_,_,Flow.VM.execution_iff.mp ((step_iff caller).mpr one),
          Flow.VM.execution_iff.mp ih,rfl⟩)

theorem preserved {i o} (trace : Trace (run tasks) s es t)
    (prev : s.world.heap.node i = some o) :
    t.world.heap.node i = some o ∧ ∀ e ∈ es, e.error ≠ i :=
  ((run_iff false).mp trace).addresses prev

theorem disjoint (prefixRun : Trace (run xs) s es u) {fs}
    (suffixRun : Trace (run ys) u fs t) :
    ∀ a ∈ es, ∀ b ∈ fs, a.error ≠ b.error :=
  by
    have initial := (run_iff false).mp prefixRun
    clear prefixRun
    induction initial with
    | done => exact fun _ h => nomatch h
    | more one rest ih =>
      intro a ha b hb
      cases ha with
      | head =>
        have across := (rest.addresses one.preserved.2.2.1).1
        exact Ne.symm ((preserved suffixRun across).2 _ hb)
      | tail _ mem => exact ih suffixRun _ mem _ hb

def execute (p : EvalSyntax.Program) : Code State (List Event) :=
  (setup p).bind fun _ => run p.tasks

theorem execution_iff (caller : Bool) :
    Trace (execute prog) {} es t ↔ EvalSyntax.Sequence caller prog.start prog.tasks es t := by
  rw [execute,then_iff]
  constructor
  · rintro ⟨m,init,body⟩
    have eq : prog.start = m := Option.some.inj ((setup_eq _).symm.trans (store_trace.mp init))
    subst m
    exact (run_iff caller).mp body
  · exact fun seq => ⟨_,store_trace.mpr (setup_eq _),(run_iff caller).mpr seq⟩

end JsProof.Test262.EvalSyntaxComposition

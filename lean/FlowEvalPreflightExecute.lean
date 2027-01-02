import FlowEvalPreflightObserve

/-!
Only one gate traversal is used. The trace exposes the initialized
environment, raw eval completion and state before any catch writes.
Its final state additionally reflects the source's handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


def attempt (caller : Bool) (p : Scenario) : Code State EvalResult.Completion :=
  (gate p.shell.place p.call.direct (p.strict caller) p.body).bind fun outcome =>
    require (outcome = p.expect caller) (applyGate p.body outcome)

theorem attempt_iff : Trace (attempt caller p) s c t ↔
    p.gate caller s = p.expect caller ∧ p.execute caller s = some (c,t) := by
  rw [Trace,trace_iff,attempt,sequence,gate_eq]
  dsimp only [Option.bind,Bind.bind]
  rw [require_eq]
  have exec := modeled p.shell.place p.call.direct (p.strict caller) p.body s
  rw [emit,sequence,gate_eq] at exec
  change effect (applyGate p.body (p.gate caller s)) s = p.execute caller s at exec
  change ((guard (p.gate caller s = p.expect caller) : Option Unit) >>= fun _ =>
    effect (applyGate p.body (p.gate caller s)) s) = _ ↔ _
  rw [exec]
  by_cases eq : p.gate caller s = p.expect caller
  · rw [guard,ite_eq_left eq]
    exact ⟨fun ok => ⟨eq,ok⟩,And.right⟩
  · rw [guard,ite_eq_right eq]
    exact ⟨(fun bad => nomatch bad),fun h => False.elim (eq h.1)⟩

def finish (p : Scenario) (caller : Bool) (s : State) (c : EvalResult.Completion) :
    Code State Unit :=
  .read fun t => global.lift id (observe p caller s (EvalResult.transfer c) t)

theorem finish_iff {z} : Trace (finish p caller s c) t () z ↔
    ∃ g, EvalPreflight.observe p caller s (EvalResult.transfer c) t = some g ∧
      z = {t with globalObj := g} := by
  rw [Trace,store_trace,finish,store_read,lift_store]
  dsimp only [global,projection]
  rw [observe_eq]
  cases EvalPreflight.observe p caller s (EvalResult.transfer c) t with
  | none => exact ⟨(fun h => nomatch h),fun ⟨_,h,_⟩ => nomatch h⟩
  | some g =>
    constructor
    · intro h
      cases h
      exact ⟨_,rfl,rfl⟩
    · rintro ⟨_,eq,rfl⟩
      cases eq
      rfl

abbrev Journey := State × EvalResult.Completion × State

def run (caller : Bool) (p : Scenario) : Code State Journey :=
  (enter p.shell).bind fun _ => .read fun s =>
    (attempt caller p).bind fun c => .read fun t =>
      (finish p caller s c).bind fun _ => .done (s,c,t)

theorem read_iff {A : Type} {k : State → Code State A} {v : A} :
    Trace (.read k) s v t ↔ Trace (k s) s v t := by
  rw [Trace,Trace,trace_iff,trace_iff,effect]

theorem run_iff {z} :
    Trace (run caller p) (initial p.shell) (s,c,t) z ↔
      ∃ g, EvalPreflight.Witness caller p g s c t ∧ z = {t with globalObj := g} := by
  rw [run,then_iff]
  constructor
  · rintro ⟨u,init,next⟩
    obtain ⟨out,w,eval,after⟩ := bind_iff.mp (read_iff.mp next)
    obtain ⟨endState,last,done⟩ := then_iff.mp (read_iff.mp after)
    obtain ⟨eq,rfl⟩ := done_iff.mp done
    cases eq
    obtain ⟨decision,act⟩ := attempt_iff.mp eval
    obtain ⟨g,checked,final⟩ := finish_iff.mp last
    exact ⟨g,⟨enter_iff.mp init,decision,act,checked⟩,final⟩
  · rintro ⟨g,w,rfl⟩
    exact ⟨_,enter_iff.mpr w.entered,read_iff.mpr (bind_iff.mpr
      ⟨_,_,attempt_iff.mpr ⟨w.decision,w.effect⟩,read_iff.mpr (then_iff.mpr
        ⟨_,finish_iff.mpr ⟨g,w.checked,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩)⟩)⟩

theorem complete :
    Trace (run caller p) (initial p.shell) (s,c,t) {t with globalObj := g} ↔
    EvalPreflight.Witness caller p g s c t := by
  rw [run_iff]
  constructor
  · rintro ⟨h,history,eq⟩
    have same : g = h := congrArg State.globalObj eq
    subst h
    exact history
  · exact fun w => ⟨_,w,rfl⟩

theorem projected :
    EvalPreflight.run caller p = some g ↔
      ∃ s c t, Trace (run caller p) (initial p.shell) (s,c,t) {t with globalObj := g} := by
  rw [EvalPreflight.run_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => complete.symm

end JsProof.Test262.EvalPreflightComposition

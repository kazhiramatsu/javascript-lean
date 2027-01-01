import JPreservationPostFinite
import JPreservationLoopAlways

/-! A recurrent post-test has no finite result. In the two concrete
    cases the very first body completes normally or continues, so
    divergence cannot be explained by a stuck inner evaluation. -/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

variable {I : T → T → Prop} {st : St} {cx : Ctx}

theorem no_run (again : Loop.Recurrent cfg c l e p I)
    (ready : Ready s c l e p emptyRV) (first : Effect cfg s c p t r)
    (proceed : mode l r = .again) (inv : I t (update emptyRV r)) :
    ¬Runs cfg s c (loop l e p) out := by
  intro run
  rw [start_iff ready,step_iff ready first] at run
  unfold finish at run
  rw [proceed] at run
  have after := (ready.move first.final first.typed first.frame).update first.result
  exact Loop.Recurrent.no_head again after inv
    ((tails_iff (Loop.Recurrent.progress again) after inv).mp run)

def repeatStmt (jump : Bool) := loop Loop.plain (Branch.literal true).val (Loop.bodyOf jump)

theorem repeating (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) (jump : Bool) :
    Source .t_stat (repeatStmt jump) ∧ Has .t_stat (repeatStmt jump) ∧
      ∀ out, ¬Runs cfg st.val cx.val (repeatStmt jump) out := by
  have test := Branch.literal_test (s := st) (c := cx) bridge state context true
  obtain ⟨r,body,again⟩ := Loop.repeating_body (st := st) (cx := cx) bridge state context jump
  have ready := Loop.literal_ready test body.source body.statement
  exact ⟨source ready.toProgram,typed ready.toProgram,fun _ => no_run (Loop.stationary test body again) ready body again rfl⟩

theorem once (ready : Ready s c l e p emptyRV) (eff : Effect cfg s c p t r)
    (proceed : mode l r = .again) {u : T} (last : Branch.Test cfg t c e u false) :
    Effect cfg s c (loop l e p) u (result "normal" (update emptyRV r)) :=
  (Schedule.next eff proceed (.halt last)).effect ready

theorem stopped (ready : Ready s c l e p emptyRV) (eff : Effect cfg s c p t r)
    (leave : mode l r = .exit) :
    Effect cfg s c (loop l e p) t (result "normal" (update emptyRV r)) :=
  (Schedule.halt eff leave).effect ready

theorem escape (ready : Ready s c l e p emptyRV) (eff : Effect cfg s c p t r)
    (untouched : mode l r = .propagate) : Effect cfg s c (loop l e p) t r :=
  (Schedule.escape eff untouched).effect ready

end JsProof.JSCert.Typed.Invariant.PostLoop

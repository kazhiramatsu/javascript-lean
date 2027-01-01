import FlowTlaQueue
import Test262TlaDelivery

/-! Settle the execution capability, consume the matching delivery and
check the rejection tracker. Completed records only observations of
the final clock, so a canonical executable witness is reconstructed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock Turn Queue Job V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def beginModule : Timed Unit :=
  (AsyncTaskComposition.operation engine .alloc).bind fun _ =>
    AsyncTaskComposition.operation engine (.on 0 .moduleDone)

theorem begin_eq : store beginModule {} = ModuleAwait.beginModule := rfl

def after (r : Outcome) : Timed Outcome :=
  .read fun c => insist c.engine.unhandled.isEmpty (.done r)

def complete (r : Outcome) : Timed Outcome :=
  .read fun c => insist c.engine.queue.isEmpty <|
    (AsyncTaskComposition.operation engine (.settle 0 r)).bind fun _ =>
      (resume .moduleDone).bind after

theorem complete_eq (c : Clock) (r : Outcome) :
    effect (complete r) c = ModuleAwait.complete c r := by
  rw [complete,effect,test,Flow.Linear.resume,AsyncTaskComposition.settled_eq,
      ModuleAwait.complete]
  dsimp only [engine,Flow.Linear.projection]
  cases c.engine.queue.isEmpty with
  | false => rfl
  | true =>
    cases c.engine.settle 0 r with
    | none => rfl
    | some s =>
      change effect ((resume .moduleDone).bind after) {c with engine := s} =
        (ModuleAwait.resume {c with engine := s} .moduleDone >>= _)
      rw [sequence,resume_eq]
      cases ModuleAwait.resume {c with engine := s} .moduleDone with
      | none => rfl
      | some p =>
        change effect (after p.1) p.2 = _
        rw [after,effect,test]; rfl

def Delivery (c : Clock) (r : Outcome) (last : Clock) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (complete r) c) (Flow.VM.start (.done r) last)

variable {c last : Clock} {r : Outcome}

theorem delivery_iff : Delivery c r last ↔ ModuleAwait.complete c r = some (r,last) := by
  rw [Delivery,Flow.Linear.trace_iff,complete_eq]

theorem Delivery.observed (h : Delivery c r last) : ModuleAwait.Completed c r last :=
  (ModuleAwait.completed (delivery_iff.mp h)).2

theorem Delivery.unique {other : Clock} (x : Delivery c r last) (y : Delivery c r other) :
    last = other :=
  congrArg Prod.snd (Option.some.inj ((delivery_iff.mp x).symm.trans (delivery_iff.mp y)))

theorem canonical (ok : ModuleAwait.Completed c r last) :
    ∃ actual, Delivery c r actual ∧ actual.reverse = last.reverse ∧
      actual.engine.queue = last.engine.queue ∧ actual.engine.unhandled = last.engine.unhandled := by
  obtain ⟨s,settle,delivery⟩ := ok.delivered
  let actual : Clock := ⟨{s with queue := []},(.moduleDone,r) :: c.reverse⟩
  have tracked : actual.engine.unhandled = last.engine.unhandled := delivery.tracker.symm
  refine ⟨actual,delivery_iff.mpr ?_,delivery.recorded.symm,delivery.drained.symm,tracked⟩
  have done : ModuleAwait.resume {c with engine := s} .moduleDone = some (r,actual) :=
    ModuleAwait.resume_exact _ _ _ delivery.queued
  unfold ModuleAwait.complete
  rw [ok.idle,settle]
  change (ModuleAwait.resume {c with engine := s} .moduleDone >>= _) = _
  rw [done]
  change ((guard actual.engine.unhandled.isEmpty : Option Unit) >>= _) = _
  rw [tracked,ok.tracked]
  rfl

theorem observed_iff :
    (∃ last, Delivery c r last) ↔ ∃ last, ModuleAwait.Completed c r last := by
  constructor
  · rintro ⟨last,h⟩; exact ⟨last,h.observed⟩
  · rintro ⟨last,h⟩
    obtain ⟨actual,run,_⟩ := canonical h
    exact ⟨actual,run⟩

theorem unobserved_supply (h : Delivery c r last) :
    let extra : Clock := {last with engine := {last.engine with fresh := last.engine.fresh + 1}}
    ModuleAwait.Completed c r extra ∧ ¬ Delivery c r extra := by
  obtain ⟨idle,⟨s,settle,d⟩,ok⟩ := h.observed
  refine ⟨⟨idle,⟨s,settle,d.queued,d.recorded,d.drained,d.tracker⟩,ok⟩,fun other => ?_⟩
  exact Nat.succ_ne_self _ (congrArg (fun t => t.engine.fresh) (other.unique h))

end JsProof.Test262.TlaComposition

import JModelModuleSourceTransfer

/-!
Queue termination is distinct from a bounded prefix. Given a terminal
queue the exact number of transitions is unique, even when adoption
and forwarding are enqueued in the opposite order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceThrows
open Test262 Test262.ModuleSourceThrows
open SourceTransfer (opening opening_iff next next_iff)
open SourceQueue (advance advance_zero advance_step)
open Flow.Linear (machine)
open ModuleSourceAwait (completed)
variable {s u : Journal} {t : Timing} {n k : Nat}

def Terminal (t : Timing) (n : Nat) (s u : Journal) :=
  Flow.Runs machine (advance (next t) n) s () u ∧ u.engine.queue = []

theorem drains (h : Terminal t n s u) : ModuleSourceThrows.Runs t s u := by
  induction n generalizing s with
  | zero =>
    cases advance_zero.mp h.1
    exact .stop h.2
  | succ _ ih =>
    obtain ⟨a,one,tail⟩ := advance_step.mp h.1
    obtain ⟨_,_,front,ran⟩ := next_iff.mp one
    exact .step front ran (ih ⟨tail,h.2⟩)

theorem terminal_iff : (∃ n, Terminal t n s u) ↔ ModuleSourceThrows.Runs t s u := by
  refine ⟨fun ⟨_,h⟩ => drains h,?_⟩
  intro h
  induction h with
  | stop empty => exact ⟨0,advance_zero.mpr rfl,empty⟩
  | step eq one _ ih =>
    obtain ⟨n,tail,done⟩ := ih
    exact ⟨n+1,advance_step.mpr ⟨_,next_iff.mpr ⟨_,_,eq,one⟩,tail⟩,done⟩

theorem length (h : Terminal t n s u) (g : Terminal t k s u) : n = k := by
  induction n generalizing k s with
  | zero =>
    cases advance_zero.mp h.1
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨_,one,_⟩ := advance_step.mp g.1
      obtain ⟨_,_,front,_⟩ := next_iff.mp one
      rw [h.2] at front
      cases front
  | succ n ih =>
    obtain ⟨a,one,tail⟩ := advance_step.mp h.1
    cases k with
    | zero =>
      cases advance_zero.mp g.1
      obtain ⟨_,_,front,_⟩ := next_iff.mp one
      rw [g.2] at front
      cases front
    | succ k =>
      obtain ⟨b,other,rest⟩ := advance_step.mp g.1
      have same := SourceQueue.unique one other
      subst b
      exact congrArg Nat.succ (ih ⟨tail,h.2⟩ ⟨rest,g.2⟩)

def Session (t : Timing) (s u : Journal) (n : Nat) :=
  Flow.Runs machine (opening t) {engine := {}} () s ∧ Terminal t n s u ∧
    u.entered = [.source,.evaluation] ∧ u.checked = [0,1] ∧ u.resumed = [0,1] ∧
    u.reports = 1 ∧ u.engine.lookup 0 = some (.settled completed) ∧
    u.engine.lookup 2 = some (.settled (rejectAt 0)) ∧
    u.engine.lookup 9 = some (.settled (rejectAt 1)) ∧ u.engine.unhandled = []

theorem session_iff : (∃ s u n, Session t s u n) ↔ Success t := by
  constructor
  · rintro ⟨s,u,n,first,last,calls,tags,returns,done,endOfTest,one,two,clean⟩
    exact ⟨s,u,opening_iff.mp first,drains last,calls,tags,returns,done,endOfTest,
      ⟨one,two⟩,last.2,clean⟩
  · rintro ⟨s,u,first,last,finish⟩
    obtain ⟨n,ran⟩ := terminal_iff.mpr last
    exact ⟨s,u,n,opening_iff.mpr first,ran,finish.entered,finish.checked,
      finish.resumed,finish.reports,finish.complete,finish.calls.1,finish.calls.2,finish.clean.2⟩

theorem both (t : Timing) : ∃ s u n, Session t s u n :=
  session_iff.mpr (all_timings t)

end JsProof.JSCert.Registered.SourceThrows

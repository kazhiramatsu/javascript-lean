import FlowBindingLifecycle

/-! The template requires the same source, helper choice, job history,
host result and retained data as the existing async binding profile.
The FIFO theorem fixes the exact budget at two reactions for a pass. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingLifecycle
open AsyncBinding (World Tag Main launched engine reported history)
open Destructuring (State)
open Flow (Runs Component)

variable {p : AsyncBinding.Program} {h strict : Bool} {ready d : State}
  {seen : Jobs} {m : Main} {z : World}

theorem replay (ok : AsyncBinding.Execution p h ready d) :
    Executes p h .normal history (reported d) :=
  split.mpr (.inr ⟨_,_,_,ok.created,AsyncBinding.body_iff.mpr ok.body,rfl,ok.jobs⟩)

theorem Executes.unique {m' : Main} {seen' : Jobs} {z' : World}
    (left : Executes p h m seen z) (right : Executes p h m' seen' z') :
    m = m' ∧ seen = seen' ∧ z = z' := by
  have a := Flow.VM.execution_iff.mp left
  have b := Flow.VM.execution_iff.mp right
  obtain ⟨same,rfl⟩ := a.deterministic b
  cases same
  exact ⟨rfl,rfl,rfl⟩

theorem accepted_iff :
    p.Passes h ↔ ∃ d, Executes p h .normal history (reported d) ∧
      AsyncBinding.verdict .normal (reported d) = .complete := by
  constructor
  · rintro ⟨ready,d,ok⟩
    exact ⟨d,replay ok,rfl⟩
  · rintro ⟨d,trace,host⟩
    apply AsyncBinding.checked_iff.mp
    rw [AsyncBinding.Program.check,(trace.replay 2).mpr (Nat.le_refl _),AsyncBinding.approved]
    exact decide_eq_true host

theorem post (ok : p.Passes h) (trace : Executes p h m seen z) :
    m = .normal ∧ seen = history ∧ z.tasks.queue = [] ∧
    z.host.reports = [Async.undef] ∧
    Destructuring.global z.data p.counter = some (.num p.expected) ∧
    ∀ n, p.run h n = some (m,z) ↔ 2 ≤ n := by
  obtain ⟨ready,d,original⟩ := ok
  obtain ⟨rfl,rfl,rfl⟩ := (replay original).unique trace
  exact ⟨rfl,rfl,rfl,rfl,original.counter,original.replay⟩

def Pass (helpers strict : Bool) (src : String) : Prop :=
  ∃ ts p d, LexedWith AsyncBinding.lexAll strict src ts ∧
    AsyncBinding.parse ts = some p ∧ Executes p helpers .normal history (reported d) ∧
    AsyncBinding.verdict .normal (reported d) = .complete

theorem pass_iff {src : String} :
    Pass h strict src ↔ AsyncBinding.Pass h strict src := by
  constructor
  · rintro ⟨ts,p,d,lex,read,trace,host⟩
    exact ⟨ts,p,lex,read,accepted_iff.mpr ⟨d,trace,host⟩⟩
  · rintro ⟨ts,p,lex,read,ok⟩
    obtain ⟨d,trace,host⟩ := accepted_iff.mp ok
    exact ⟨ts,p,d,lex,read,trace,host⟩

end JsProof.Test262.BindingLifecycle

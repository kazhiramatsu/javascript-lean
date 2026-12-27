import Test262YieldParse

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Yielding
open Write

/-!
Both effective Scripts run the checked declarations and two consecutive
requests. Assertions in between observe the suspended heap. Exceptional
returns include the original exception class and all cleanup writes.
-/

theorem second_iff {strict p pause a b} :
    (secondRequest strict p pause).run a = some (.ok (),b) ↔
    Observed (getResult strict p pause) a p.expected b := by
  rw [secondRequest]
  cases p.expected with
  | none =>
    constructor
    · exact .normal
    · intro h; cases h; assumption
  | some e =>
    rw [observed_iff]
    constructor
    · rintro ⟨u,h,rfl⟩; exact .caught h
    · intro h; cases h; exact ⟨_, by assumption, rfl⟩

theorem yield_frame {strict body s pause loop t}
    (h : (enter strict body).run s = some (.ok (pause,loop),t)) :
    (firstRequest strict body).run s =
      some (.ok ⟨pause,t.locals,loop⟩,{ t with locals := [] }) := by
  rw [firstRequest,normal_bind h]
  rfl

theorem caller_restored {saved a caller outcome t}
    (h : a.run {caller with locals := saved.bindings} = some (outcome,t)) :
    (resumeBody saved a).run caller = some (outcome,{ t with locals := caller.locals }) := by
  simp only [resumeBody,h]

theorem return_skips_body (strict : Bool) (p q : Body) (s : Suspended) (v : Value) :
    request strict p s (.leave v) = request strict q s (.leave v) := rfl

theorem return_cleanup {strict body pause v s t value} :
    (request strict body pause (.leave v)).run s = some (.ok value,t) ↔
      Closed pause.active.active s (.ok ()) t (.ok ()) ∧ value = v :=
  returning_iff

theorem next_finished {strict body pause v s t}
    (h : (proceed strict body pause v).run s = some (.ok (),t)) :
    (request strict body pause (.next v)).run s = some (.ok .undef,t) := by
  rw [request,normal_bind h]
  rfl

theorem fresh_result (s : State) (v : Value) (done : Bool) :
    (publish none v done).run s = some (.ok (),
      s.allocate (.object [(.name "value",.data v true),(.name "done",.data (.flag done) true)])) := rfl

structure Run (strict : Bool) (p : Task) (final : State) : Prop where
  steps : ∃ setup yielded pause displayed saved returned,
    (start p).run p.begin = some (.ok (),setup) ∧
    (firstRequest strict p.body).run setup = some (.ok pause,yielded) ∧
    (publish p.first .undef false).run yielded = some (.ok (),displayed) ∧
    Sequence (observe false) displayed p.between saved ∧
    Observed (getResult strict p pause) saved p.expected returned ∧
    Sequence (observe false) returned p.after final

theorem run_iff {strict p final} :
    (execute strict p).run p.begin = some (.ok (),final) ↔ Run strict p final := by
  rw [execute,then_normal_iff]
  constructor
  · rintro ⟨setup,init,tail⟩
    obtain ⟨pause,yielded,first,tail⟩ := bind_normal_iff.mp tail
    obtain ⟨displayed,display,tail⟩ := then_normal_iff.mp tail
    obtain ⟨saved,checks,tail⟩ := then_normal_iff.mp tail
    obtain ⟨finished,second,rest⟩ := then_normal_iff.mp tail
    exact ⟨setup,yielded,pause,displayed,saved,finished,init,first,display,
      sequence_iff.mp checks,second_iff.mp second,sequence_iff.mp rest⟩
  · intro h
    obtain ⟨setup,yielded,pause,displayed,saved,finished,init,first,display,checks,second,rest⟩ := h.steps
    exact ⟨setup,init,bind_normal_iff.mpr ⟨pause,yielded,first,then_normal_iff.mpr
      ⟨displayed,display,then_normal_iff.mpr ⟨saved,sequence_iff.mpr checks,then_normal_iff.mpr
      ⟨finished,second_iff.mpr second,sequence_iff.mpr rest⟩⟩⟩⟩⟩

theorem Run.unique {strict p a b} (x : Run strict p a) (y : Run strict p b) : a = b := by
  cases (run_iff.mpr x).symm.trans (run_iff.mpr y)
  rfl

theorem checked_iff {strict p} :
    Task.check p strict = true ↔ ∃ final, Run strict p final := by
  constructor
  · intro h
    rw [Task.check] at h
    cases exec : (execute strict p).run p.begin with
    | none => rw [exec] at h; cases h
    | some r =>
      rcases r with ⟨v,final⟩
      cases v with
      | error => rw [exec] at h; cases h
      | ok u => exact ⟨final,run_iff.mp exec⟩
  · rintro ⟨t,h⟩
    rw [Task.check,run_iff.mpr h]

theorem both_iff {p : Task} : p.all = true ↔ ∀ strict, ∃ final, Run strict p final := by
  rw [Task.all,Bool.and_eq_true,checked_iff,checked_iff]
  constructor
  · rintro ⟨sloppy,strict⟩ b
    cases b
    · exact sloppy
    · exact strict
  · intro h; exact ⟨h false,h true⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p final, LexedWith Write.lexAll strict effective ts ∧ parse ts = some p ∧ Run strict p final

theorem pass {src header body : String} {ts : Tokens} {p : Task}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lexed : Write.lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluated : p.all = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨final,h⟩ := both_iff.mp evaluated strict
  exact ⟨ts,p,final,lexedWith Write.lexAll bind comment lexed strict,parsed,h⟩

end JsProof.Test262.Destructuring.Yielding

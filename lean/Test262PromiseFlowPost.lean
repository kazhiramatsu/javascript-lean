import Test262PromiseFlowExec

/-!
A positive script covers all trials in order and every trial ends with an empty queue and no unhandled rejection. A diagnostic instead requires precisely one unhandled rejection and recovers the actual reason from the native ledger.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
theorem Stop.notice {s : Stop} {r : Report} (native : s.stage.custom = false)
    (ok : s.run = some r) : r.notice = some s.stage.attempt.why.value ∧ r.world.queue = [] := by
  rw [s.normal_form] at ok
  rw [native] at ok
  cases ok
  refine ⟨?_,?_⟩ <;> cases s.stage <;> rfl

def passive : Cleanup → Bool
  | .missing | .invalid _ | .undef | .null => true
  | _ => false

theorem masked (why : Values.Text) (method : Cleanup) (ok : passive method = true) :
    ∃ r, Stop.run ⟨.resolve (.text why),false,method⟩ = some r ∧
    r.clean = true ∧ rejectedText r.trace = some why ∧ writes .reject r.trace = 1 ∧
    writes .returns r.trace = 0 := by
  cases method <;> try cases ok
  all_goals exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem Stop.called {s : Stop} {key : Counter} {isObject : Bool} {r : Report}
    (log : s.cleanup = .log key isObject) (native : s.stage.custom = false)
    (distinct : key ≠ .next) (ok : s.run = some r) :
    writes key r.trace = if s.stage.live then 1 else 0 := by
  rw [s.normal_form] at ok
  rw [native,log] at ok
  cases ok
  have begin : writes key s.before = 0 := by
    have next : writes key (effective s.countNext .next) = 0 := by
      cases key <;> try exact (distinct rfl).elim
      all_goals cases s.countNext <;> rfl
    have get : writes key s.stage.attempt.effects = 0 := by cases s.stage <;> rfl
    unfold before
    rw [writes_append,writes_append,writes_append,next,get]
    rfl
  rw [writes_append,writes_append,writes_append,begin]
  cases s.stage.live <;> cases key <;> rfl

theorem Trials.length {op : Comb} {tests : List Test} {xs : List Input} {rs : List Report}
    (ok : Trials op tests xs rs) : rs.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem Trials.covered {op : Comb} {tests : List Test} {xs : List Input} {rs : List Report}
    (ok : Trials op tests xs rs) {x : Input} (mem : x ∈ xs) :
    ∃ r ∈ rs, Trial op x r ∧ Valid tests r := by
  induction ok with
  | nil => cases mem
  | cons step valid _ ih =>
    cases mem with
    | head => exact ⟨_,.head _,step,valid⟩
    | tail _ tail =>
      obtain ⟨r,inTail,trial,empty⟩ := ih tail
      exact ⟨r,.tail _ inTail,trial,empty⟩

theorem Trials.complete {op : Comb} {tests : List Test} {xs : List Input} {rs : List Report}
    (ok : Trials op tests xs rs) {r : Report} (mem : r ∈ rs) :
    ∃ x ∈ xs, Trial op x r ∧ Valid tests r := by
  induction ok with
  | nil => cases mem
  | cons step valid _ ih =>
    cases mem with
    | head => exact ⟨_,.head _,step,valid⟩
    | tail _ tail =>
      obtain ⟨x,inTail,trial,empty⟩ := ih tail
      exact ⟨x,.tail _ inTail,trial,empty⟩

structure File.Post (f : File) (rs : List Report) : Prop where
  length : rs.length = f.inputs.length
  covered : ∀ x ∈ f.inputs, ∃ r ∈ rs, Trial f.op x r ∧ Valid f.tests r
  final : ∀ r ∈ rs, r.world.queue = [] ∧ r.world.unhandled = [] ∧
    (∀ t ∈ f.tests, t.holds r = true) ∧ (∀ b ∈ r.checks, b = true)

theorem File.Success.post {f : File} {rs : List Report} (h : f.Success rs) :
    f.Post rs := by
  have a := h.execution.trials
  refine ⟨a.length,fun _ => a.covered,?_⟩
  intro r m
  obtain ⟨_,_,_,valid⟩ := a.complete m
  refine ⟨valid.quiet,?_,valid.outer,valid.inner⟩
  have clean := h.quiet r m
  unfold Report.clean at clean
  cases z : r.world.unhandled with
  | nil => rfl
  | cons => rw [z] at clean; cases clean

theorem Report.notice_iff {r : Report} {why : Async.Value} :
    r.notice = some why ↔ r.native = true ∧ r.world.unhandled = [0] ∧
      r.world.lookup 0 = some (.settled (.rejected why)) := by
  constructor
  · intro h
    unfold notice at h
    cases native : r.native <;> rw [native] at h
    · cases h
    cases dirty : r.world.unhandled <;> rw [dirty] at h
    · cases h
    rename_i k tail
    cases k <;> cases tail <;> try cases h
    cases state : r.world.lookup 0 <;> rw [state] at h
    · cases h
    rename_i promise
    cases promise with
    | pending => cases h
    | settled out =>
      cases out <;> cases h
      exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨native,dirty,state⟩
    unfold notice
    rw [native,dirty,state]
    rfl

theorem File.diagnostic_reason {f : File} (ok : f.diagnostic = true) :
    ∃ r why, f.Execution [r] ∧ r.world.queue = [] ∧ r.notice = some why ∧
      r.world.unhandled = [0] ∧ r.world.lookup 0 = some (.settled (.rejected why)) ∧
      f.check = false := by
  unfold diagnostic at ok
  cases h : f.run <;> rw [h] at ok
  · cases ok
  rename_i rs
  cases rs with
  | nil => cases ok
  | cons r tail =>
    cases tail
    case cons => cases ok
    change r.notice.isSome = true at ok
    have run := run_iff.mp h
    obtain ⟨_,_,_,valid⟩ := run.trials.complete (r := r) (.head _)
    cases seen : r.notice with
    | none => rw [seen] at ok; cases ok
    | some why =>
      obtain ⟨_,dirty,state⟩ := Report.notice_iff.mp seen
      refine ⟨r,why,run,valid.quiet,seen,dirty,state,?_⟩
      rw [check,h]
      change (r.clean && true) = false
      unfold Report.clean
      rw [dirty]
      rfl

theorem File.separate {f : File} (ok : f.diagnostic = true) : f.check = false := by
  obtain ⟨_,_,_,_,_,_,_,failed⟩ := diagnostic_reason ok
  exact failed

end JsProof.Test262.PromiseFlow

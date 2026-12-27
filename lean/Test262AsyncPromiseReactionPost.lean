import Test262AsyncPromiseReactionTrace

/-!
The host checks every callback, including jobs after the first success notice. An unhandled rejection of the result of a sibling handler prevents certification. All source-designated checks and their entry and exit prefixes are preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Reactions
open Async (Outcome bind_some)

def resolved (w : Core) (id : Nat) :=
  match w.tasks.lookup id with
  | some (.settled _) => true
  | _ => false

def tidy (w : Core) :=
  w.tasks.queue.isEmpty && w.tasks.unhandled.isEmpty &&
    (List.range w.tasks.fresh).all (resolved w)

def World.complete (w : World) (p : Program) : Bool :=
  let obs := view w.core.trace
  tidy w.core && obs.checks && decide (obs.reports = [Async.undef]) &&
    (!p.helper || (!obs.sequence.isEmpty && PromiseMethod.successive 0 obs.sequence))

def Program.verify (p : Program) (strict : Bool) : Bool := (p.run strict).any (·.complete p)

def check (m : Modes) (p : Program) : Bool :=
  (!m.includes false || p.verify false) && (!m.includes true || p.verify true)

structure Ran (strict : Bool) (p : Program) (first : Core) (jobs : List Job) (last : World) : Prop where
  start : p.launch strict = some (Async.unitResult,first)
  steps : Runs (machine (p.config strict)) ⟨first,[]⟩ jobs last

structure Success (strict : Bool) (p : Program) (w : World) : Prop where
  execution : ∃ first jobs, Ran strict p first jobs w ∧ jobs.length ≤ 64
  complete : w.complete p = true

variable {p : Program} {strict : Bool} {s : Core} {t u : World} {jobs : List Job}

theorem run_iff {n : Nat} :
    p.runWith strict n = some t ↔
      ∃ first history, Ran strict p first history t ∧ history.length ≤ n := by
  unfold Program.runWith
  constructor
  · intro h
    obtain ⟨⟨r,w⟩,start,h⟩ := bind_some h
    obtain ⟨ok,h⟩ := AsyncPromiseIter.guardSome h
    have init : r = Async.unitResult := of_decide_eq_true ok
    subst r
    obtain ⟨history,steps,bound⟩ := Engine.sound h
    exact ⟨w,history,⟨start,steps⟩,bound⟩
  · rintro ⟨first,history,run,le⟩
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [run.start]
    exact run.steps.replay extra

theorem Ran.unique {b : Core} {other : List Job}
    (h : Ran strict p s jobs t) (k : Ran strict p b other u) :
    s = b ∧ jobs = other ∧ t = u := by
  have eq := Option.some.inj (h.start.symm.trans k.start)
  cases eq
  exact ⟨rfl,h.steps.deterministic k.steps⟩

theorem Ran.replay (h : Ran strict p s jobs t) (n : Nat) :
    p.runWith strict n = some t ↔ jobs.length ≤ n := by
  constructor
  · intro replay
    obtain ⟨_,_,other,ok⟩ := run_iff.mp replay
    rw [(h.unique other).2.1]
    exact ok
  · exact fun le => run_iff.mpr ⟨_,_,h,le⟩

theorem Ran.history (h : Ran strict p s jobs t) :
    Journal (p.config strict) s.trace jobs t.journal t.core.trace := by
  obtain ⟨rows,log,records⟩ := journal h.steps
  change t.journal = rows at log
  rw [log]
  exact records

theorem verify_iff : p.verify strict = true ↔ ∃ t, Success strict p t := by
  unfold Program.verify Program.run
  constructor
  · intro h
    cases run : p.runWith strict 64 with
    | none => rw [run] at h; cases h
    | some last =>
      rw [run,Option.any_some] at h
      exact ⟨last,run_iff.mp run,h⟩
  · rintro ⟨last,execution,complete⟩
    rw [run_iff.mpr execution]
    exact complete

theorem check_iff {required : Modes} :
    check required p = true ↔
      ∀ strict, required.includes strict = true → ∃ t, Success strict p t := by
  unfold check
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ strict mode
    apply verify_iff.mp
    cases strict
    · rw [mode] at a; exact a
    · rw [mode] at b; exact b
  · intro modes
    constructor
    · cases m : required.includes false with
      | false => rfl
      | true => exact verify_iff.mpr (modes false m)
    · cases m : required.includes true with
      | false => rfl
      | true => exact verify_iff.mpr (modes true m)

theorem all_resolved {ids : List Nat} (ok : ids.all (resolved s) = true) :
    ∀ id ∈ ids, ∃ r, s.tasks.lookup id = some (.settled r) := by
  induction ids with
  | nil => exact fun _ h => nomatch h
  | cons id ids ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro k member
    cases member with
    | tail _ later => exact ih ok.2 _ later
    | head =>
      have valid := ok.1
      unfold resolved at valid
      cases slot : s.tasks.lookup id with
      | none => rw [slot] at valid; cases valid
      | some state =>
        cases state with
        | settled r => exact ⟨r,rfl⟩
        | pending ks => rw [slot] at valid; cases valid

theorem empty {α : Type} {xs : List α} (ok : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => cases ok

theorem checks_stick {v : View} {effects : List Event}
    (failed : v.checks = false) : (effects.foldl View.next v).checks = false := by
  induction effects generalizing v with
  | nil => exact failed
  | cons e rest ih =>
    apply ih
    cases e with
    | increment cell => cases cell <;> exact failed
    | check => simp only [View.next,failed,Bool.false_and]
    | diagnostic => rfl
    | _ => exact failed

theorem checked_prefix {before after : List Event}
    (ok : (view (before ++ after)).checks = true) : (view before).checks = true := by
  cases eq : (view before).checks with
  | true => rfl
  | false =>
    have bad := checks_stick (effects := after) eq
    unfold view at ok
    rw [extend] at ok
    exact Bool.false_ne_true (bad.symm.trans ok) |>.elim

structure Post (strict : Bool) (p : Program) (t : World) : Prop where
  drained : t.core.tasks.queue = []
  handled : t.core.tasks.unhandled = []
  resolved : ∀ id ∈ List.range t.core.tasks.fresh, ∃ r,
    t.core.tasks.lookup id = some (.settled r)
  checked : (view t.core.trace).checks = true
  notified : (view t.core.trace).reports = [Async.undef]
  sequence : p.helper = true → (view t.core.trace).sequence.isEmpty = false ∧
      PromiseMethod.successive 0 (view t.core.trace).sequence = true
  invocations : ∀ entry ∈ t.journal, Recorded (p.config strict) entry ∧
    (view entry.prior).checks = true ∧ (view entry.after).checks = true
  replay : ∃ first history, Ran strict p first history t ∧
    Journal (p.config strict) first.trace history t.journal t.core.trace ∧
    (∀ n, p.runWith strict n = some t ↔ history.length ≤ n)

theorem Success.post (ok : Success strict p t) : Post strict p t := by
  obtain ⟨⟨first,history,run,_⟩,ok⟩ := ok
  unfold World.complete tidy at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨q,u⟩,all⟩,checks⟩,notices⟩,sequence⟩ := ok
  refine ⟨empty q,empty u,all_resolved all,checks,of_decide_eq_true notices,?_,?_,
    first,history,run,run.history,run.replay⟩
  · intro helper
    rw [helper] at sequence
    have seq := Bool.and_eq_true_iff.mp (show (!_ && _) = true from sequence)
    refine ⟨?_,seq.2⟩
    cases isEmpty : (view t.core.trace).sequence.isEmpty with
    | false => rfl
    | true =>
      have ne := seq.1
      rw [isEmpty] at ne
      cases ne
  · intro entry member
    obtain ⟨recorded,_,right,_,after⟩ := run.history.cut entry member
    obtain ⟨_,written,_⟩ := recorded.extendsLog
    rw [after] at checks
    have endOK := checked_prefix checks
    refine ⟨recorded,?_,endOK⟩
    rw [written] at endOK
    exact checked_prefix endOK

theorem unhandled {id : Nat} (run : Ran strict p s jobs t)
    (rejection : id ∈ t.core.tasks.unhandled) : ¬ p.verify strict = true := by
  intro ok
  obtain ⟨_,success⟩ := verify_iff.mp ok
  obtain ⟨_,_,other,_⟩ := success.execution
  rw [(run.unique other).2.2,success.post.handled] at rejection
  cases rejection

end JsProof.Test262.AsyncPromiseReaction

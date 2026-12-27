import Test262DynamicClockLive
import Test262DynamicHandledThen

/-!
A callback can see a namespace only after the module has finished.
Separate a non-terminating evaluation from a failed callback, and separate
the host's clock assumptions from the two JavaScript assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicClock
open ModuleLive
open DynamicHandledThen (Report drive ready Observed)

/-- Two untagged templates, with String applied to safe whole milliseconds.
    The second message deliberately contains '>' while its test uses '<='. -/
inductive Message where
  | lower (milliseconds : Nat)
  | upper (milliseconds duration : Nat)
  deriving DecidableEq, Repr

def Message.render : Message → String
  | .lower n => toString n ++ " > 100"
  | .upper n duration => toString n ++ " > " ++ toString duration

abbrev Assertions := List (Bool × Message)

def inspect (milliseconds duration : Nat) : Assertions :=
  let a := threshold milliseconds
  let first := (a,Message.lower milliseconds)
  if a then [first,(within milliseconds duration,.upper milliseconds duration)]
  else [first]

def passed (c : Clock) (last : Nat) : Bool :=
  (inspect (inner c last) (outer c last)).all Prod.fst

/-- Side conditions for the exact natural difference, weaker than a
    monotone clock. An intervening wall-clock rollback may fail the check. -/
structure Timing (c : Clock) (last : Nat) : Prop where
  bounds : Bounded c
  polls : ∀ i, i ≤ last → c 1 ≤ c (i+2)
  final : c 0 ≤ c (last+3)

theorem Ordered.timing {c : Clock} (h : Ordered c) (last : Nat) : Timing c last :=
  ⟨h.bounds,fun _ _ => h.monotone (Nat.succ_le_succ (Nat.zero_le _)),
   h.monotone (Nat.zero_le _)⟩

variable {c : Clock} {last : Nat} {owner : String} {s t u : Env} {r : Report}

theorem checked (p : Poll c 0 last) :
    inspect (inner c last) (outer c last) =
      [(true,.lower (inner c last)),
       (within (inner c last) (outer c last),.upper (inner c last) (outer c last))] := by
  unfold inspect
  rw [(threshold_iff _).mpr p.first.2.1]
  rfl

theorem accepted_iff (p : Poll c 0 last) (h : Bounded c) :
    passed c last = true ↔ inner c last ≤ outer c last := by
  unfold passed
  rw [checked p]
  change (true && (within _ _ && true)) = true ↔ _
  rw [Bool.true_and,Bool.and_true]
  exact within_iff h last

/-- The two subscriptions are installed by the Script before any module
    reaction runs. Until the module breaks, neither callback is queued. -/
theorem pending : ∃ a, DynamicHandledThen.attach ready 0 = some a ∧
    a.lookup 0 = some (.pending [()]) ∧ a.lookup 1 = some (.pending [()]) ∧
    a.lookup 2 = some (.pending []) ∧ a.queue = [] := ⟨_,rfl,rfl,rfl,rfl,rfl⟩

/-- A completed run needs the final module state before fulfilling the
    promise with the namespace. Each read by the synchronous handler has
    that same state. No code changes the environment between reads. -/
structure Finish (c : Clock) (owner : String) (s : Env) (last : Nat)
    (before after : Env) (report : Report) : Prop where
  dates : Timing c last
  beginLoop : setValue s (start owner) (stamp (c 1)) = some (.value (stamp (c 1)),before)
  loop : Executes c owner 0 before last after
  thenMissing : member (db owner) after "then" (.space owner) = some (.value undef)
  read : member (db owner) after "time" (.space owner) =
    some (.value (stamp (inner c last)))
  reaction : drive ready 0 (passed c last) = some report

theorem completion_iff (initial : Initial owner s) :
    (∃ t u r, Finish c owner s last t u r) ↔ Timing c last ∧ Poll c 0 last := by
  constructor
  · rintro ⟨_,_,_,steps⟩
    exact ⟨steps.dates, steps.loop.poll⟩
  · rintro ⟨dates,p⟩
    obtain ⟨t,entry,live⟩ := initial.beginLoop c
    obtain ⟨u,steps⟩ := p.execute live
    obtain ⟨read,noThen⟩ := initial.observed steps
    obtain ⟨r,ran,_⟩ := DynamicHandledThen.run (passed c last)
    exact ⟨t,u,r,dates,entry,steps,noThen,read,ran⟩

theorem Finish.observed (run : Finish c owner s last t u r) :
    Observed (passed c last) r := by
  obtain ⟨_,a,b⟩ := DynamicHandledThen.run (passed c last)
  cases Option.some.inj (a.symm.trans run.reaction)
  exact b

theorem Finish.done_iff (run : Finish c owner s last t u r) :
    r.notices = [[.scalar .undef]] ↔ inner c last ≤ outer c last := by
  rw [run.observed.done, ← accepted_iff run.loop.poll run.dates.bounds]
  cases passed c last <;> decide

theorem Finish.failed (run : Finish c owner s last t u r) (slow : outer c last < inner c last) :
    r.notices = [[.testError 0]] ∧ r.state.unhandled = [] := by
  have no : ¬ passed c last = true := fun yes =>
    (Nat.not_lt.mpr ((accepted_iff run.loop.poll run.dates.bounds).mp yes)) slow
  exact ⟨by rw [run.observed.done, ite_eq_right no],run.observed.quiet.1⟩

theorem Finish.unique (a : Finish c owner s last t u r) {j : Nat} {v w : Env} {q : Report}
    (b : Finish c owner s j v w q) : last = j ∧ t = v ∧ u = w ∧ r = q := by
  obtain ⟨sameStart⟩ := (Prod.mk.inj (Option.some.inj (a.beginLoop.symm.trans b.beginLoop))).2
  obtain ⟨sameLast,sameFinal⟩ := a.loop.unique b.loop
  subst j
  exact ⟨rfl,rfl,sameFinal,Option.some.inj (a.reaction.symm.trans b.reaction)⟩

theorem Finish.script (run : Finish c owner s last t u r) (order : Ordered c) :
    inspect (inner c last) (outer c last) =
      [(true,.lower (inner c last)), (true,.upper (inner c last) (outer c last))] ∧
    Observed true r := by
  have yes := enclosed order last
  have agree : passed c last = true := by
    unfold passed
    rw [checked run.loop.poll,yes]
    rfl
  exact ⟨by rw [checked run.loop.poll,yes], agree ▸ run.observed⟩

theorem success_iff (initial : Initial owner s) (order : Ordered c) :
    (∃ last t u r, Finish c owner s last t u r ∧ Observed true r) ↔ Progress c := by
  constructor
  · rintro ⟨i,_,_,_,run,_⟩
    exact progress.mp ⟨i,run.loop.poll⟩
  · intro crossed
    obtain ⟨i,p⟩ := progress.mpr crossed
    obtain ⟨t,u,r,run⟩ := (completion_iff initial).mpr ⟨order.timing i,p⟩
    exact ⟨i,t,u,r,run,(run.script order).2⟩

theorem no_callback (stuck : ¬ Progress c) : ¬ Finish c owner s last t u r :=
  fun run => stuck (progress.mp ⟨last,run.loop.poll⟩)

end JsProof.Test262.DynamicClock

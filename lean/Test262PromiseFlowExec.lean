import Test262PromiseFlowUser

/-!
A Checkpoint consists of one trial or a finite sequence of independent trials with the counter reset at each iteration. Source assertions and FIFO completion are required for both classes. Only the absence of every unhandled rejection allows a passing Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
open AsyncPromiseDispatch (accepted accepted_iff thenSome)
open Async (bind_some)

def Input.run (op : Comb) : Input → Option Report
  | .stopped stop => stop.run
  | .getter xs => getterRun op xs
  | .ordered p ids => orderedRun op p ids
  | .swap replacement => some (consume op (.replace replacement) true)
  | .poison calls raises => some (poisoned op calls raises)

inductive Trial (op : Comb) : Input → Report → Prop where
  | stopped {stop : Stop} {r : Report} :
    stop.run = some r → Trial op (.stopped stop) r
  | getter {xs : List Seed} {r : Report} :
    Queued op xs r → Trial op (.getter xs) r
  | ordered {p : Probe} {ids : List Nat} {r : Report} :
    orderedRun op p ids = some r → Trial op (.ordered p ids) r
  | swap (side : Bool) : Trial op (.swap side) (consume op (.replace side) true)
  | poison (calls raises : Bool) : Trial op (.poison calls raises) (poisoned op calls raises)

theorem trial_iff {op : Comb} {x : Input} {r : Report} :
    x.run op = some r ↔ Trial op x r := by
  constructor
  · intro h
    cases x with
    | stopped => exact .stopped h
    | getter => exact .getter (getter_iff.mp h)
    | ordered => exact .ordered h
    | swap => cases h; exact .swap _
    | poison => cases h; exact .poison _ _
  · intro h
    cases h with
    | stopped p | ordered p => exact p
    | getter p => exact getter_iff.mpr p
    | swap | poison => rfl

def Report.checked (r : Report) (tests : List Test) : Bool :=
  r.world.queue.isEmpty && accepted r.checks && tests.all (Test.holds r)

structure Valid (tests : List Test) (r : Report) : Prop where
  quiet : r.world.queue = []
  inner : ∀ b ∈ r.checks, b = true
  outer : ∀ t ∈ tests, t.holds r = true

theorem every_iff {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ mem => (nomatch mem),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,rest⟩ y mem
      cases mem with
      | head => exact head
      | tail _ m => exact rest y m
    · intro h
      exact ⟨h x (.head _),fun y m => h y (.tail _ m)⟩

theorem checked_iff {r : Report} {tests : List Test} : r.checked tests = true ↔ Valid tests r := by
  rw [Report.checked,Bool.and_eq_true,Bool.and_eq_true,every_iff,accepted_iff]
  constructor
  · rintro ⟨⟨empty,inner⟩,outer⟩
    refine ⟨?_,inner,outer⟩
    cases h : r.world.queue with
    | nil => rfl
    | cons => rw [h] at empty; cases empty
  · intro good
    rw [good.quiet]
    exact ⟨⟨rfl,good.inner⟩,good.outer⟩

def runList (op : Comb) (tests : List Test) : List Input → Option (List Report)
  | [] => some []
  | x :: xs => do
    let r ← x.run op
    if r.checked tests then
      return r :: (← runList op tests xs)
    else none

inductive Trials (op : Comb) (tests : List Test) : List Input → List Report → Prop where
  | nil : Trials op tests [] []
  | cons {x r xs rs} : Trial op x r → Valid tests r → Trials op tests xs rs →
    Trials op tests (x :: xs) (r :: rs)

theorem Trials.run {op : Comb} {tests : List Test} {xs : List Input} {rs : List Report}
    (trace : Trials op tests xs rs) : runList op tests xs = some rs := by
  induction trace with
  | nil => rfl
  | cons trial ok _ ih =>
    rw [runList]
    apply thenSome (trial_iff.mpr trial)
    rw [checked_iff.mpr ok]
    exact thenSome ih rfl

theorem runList_iff {op : Comb} {tests : List Test} {xs : List Input} {rs : List Report} :
    runList op tests xs = some rs ↔ Trials op tests xs rs := by
  refine ⟨?_,Trials.run⟩
  induction xs generalizing rs with
  | nil => intro h; cases h; exact .nil
  | cons x xs ih =>
    intro run
    rw [runList] at run
    obtain ⟨r,first,more⟩ := bind_some run
    cases h : r.checked tests <;> rw [h] at more
    · cases more
    · obtain ⟨_,done,eq⟩ := bind_some more
      cases eq
      exact .cons (trial_iff.mp first) (checked_iff.mp h) (ih done)

def File.run (f : File) : Option (List Report) :=
  if f.inputs.isEmpty || f.tests.isEmpty then none else runList f.op f.tests f.inputs

structure File.Execution (f : File) (rs : List Report) : Prop where
  inputs : f.inputs.isEmpty = false
  observations : f.tests.isEmpty = false
  trials : Trials f.op f.tests f.inputs rs

theorem File.run_iff {f : File} {rs : List Report} : f.run = some rs ↔ f.Execution rs := by
  constructor
  · intro h
    unfold run at h
    cases a : f.inputs.isEmpty <;> cases b : f.tests.isEmpty <;> rw [a,b] at h
    · exact ⟨a,b,runList_iff.mp h⟩
    all_goals cases h
  · intro h
    unfold run
    rw [h.inputs,h.observations]
    exact h.trials.run

theorem File.Execution.unique {f : File} {rs ts : List Report}
    (h : f.Execution rs) (p : f.Execution ts) : rs = ts :=
  Option.some.inj ((run_iff.mpr h).symm.trans (run_iff.mpr p))

def Report.clean (r : Report) : Bool := r.world.unhandled.isEmpty

def File.check (f : File) : Bool := f.run.any (fun rs => rs.all Report.clean)

structure File.Success (f : File) (rs : List Report) : Prop where
  execution : f.Execution rs
  quiet : ∀ r ∈ rs, r.clean = true

theorem File.check_iff (f : File) : f.check = true ↔ ∃ rs, f.Success rs := by
  constructor
  · intro h
    unfold check at h
    cases e : f.run <;> rw [e] at h
    · cases h
    · exact ⟨_,run_iff.mp e,(every_iff _ _).mp h⟩
  · rintro ⟨rs,h⟩
    rw [check,run_iff.mpr h.execution]
    exact (every_iff _ _).mpr h.quiet

def Report.notice (r : Report) : Option Async.Value :=
  match r.native,r.world.unhandled,r.world.lookup 0 with
  | true,[0],some (.settled (.rejected reason)) => some reason
  | _,_,_ => none

def File.diagnostic (f : File) : Bool :=
  match f.run with
  | some [r] => r.notice.isSome
  | _ => false

end JsProof.Test262.PromiseFlow

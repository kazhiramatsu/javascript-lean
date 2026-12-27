import Test262PromiseLiftTrace

/-!
An assertion group must consume the observed completion and leave no queued job or unhandled rejection. A file includes at least one trial and uses exactly the helper named by its source assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Async (bind_some)

theorem every {α : Type} (xs : List α) (pred : α → Bool) :
    xs.all pred = true ↔ ∀ x ∈ xs, pred x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ mem => (nomatch mem),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ y m
      cases m with
      | head => exact a
      | tail _ rest => exact b _ rest
    · intro h
      exact ⟨h x (.head _),fun y mem => h y (.tail _ mem)⟩

theorem empty {α : Type} (xs : List α) : xs.isEmpty = true ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons => constructor <;> intro h <;> cases h

structure Confirmed (p : Trial) (out : End) : Prop where
  asks : p.tests.isEmpty = false
  observed : (if p.tests.any Check.raisesError then (failure out).isSome else (normal out).isSome) = true
  claims : ∀ c ∈ p.tests, c.holds p out = true
  drained : out.2.extra.ledger.queue = []
  handled : out.2.extra.ledger.unhandled = []

theorem confirmed_iff {p : Trial} {out : End} : p.checked out = true ↔ Confirmed p out := by
  rw [Trial.checked,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      (show (!p.tests.isEmpty) = true ↔ p.tests.isEmpty = false from by
        cases p.tests.isEmpty <;> decide),every,empty,empty]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    exact ⟨a,b,c,d,e⟩
  · intro h
    exact ⟨⟨⟨⟨h.asks,h.observed⟩,h.claims⟩,h.drained⟩,h.handled⟩

def runAll : List Trial → Option (List End)
  | [] => some []
  | p :: rest => do
    let out ← p.run
    if p.checked out then
      return out :: (← runAll rest)
    else none

inductive Runs : List Trial → List End → Prop where
  | nil : Runs [] []
  | cons {p out ps os} : Returned p out → Confirmed p out → Runs ps os →
    Runs (p :: ps) (out :: os)

theorem thenSome {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : β}
    (known : x = some a) (ok : f a = some b) : (x >>= f) = some b := by
  rw [known]
  exact ok

theorem Runs.complete {ps os} (h : Runs ps os) : runAll ps = some os := by
  induction h with
  | nil => rfl
  | cons earlier claim _ ih =>
    rw [runAll]
    apply thenSome (returned_iff.mpr earlier)
    rw [confirmed_iff.mpr claim]
    exact thenSome ih rfl

theorem runs_iff {ps os} : runAll ps = some os ↔ Runs ps os := by
  refine ⟨?_,Runs.complete⟩
  induction ps generalizing os with
  | nil => intro h; cases h; exact .nil
  | cons p ps ih =>
    intro h
    rw [runAll] at h
    obtain ⟨out,run,h⟩ := bind_some h
    cases a : p.checked out <;> rw [a] at h
    · cases h
    · obtain ⟨_,tail,done⟩ := bind_some h
      cases done
      exact .cons (returned_iff.mp run) (confirmed_iff.mp a) (ih tail)

def File.run (f : File) : Option (List End) :=
  if f.trials.isEmpty then none else runAll f.trials

def File.check (f : File) (helper : Bool) :=
  (f.helper == helper) && f.run.isSome

structure File.Execution (f : File) (outs : List End) : Prop where
  present : f.trials.isEmpty = false
  steps : Runs f.trials outs

theorem File.run_iff {f : File} {outs : List End} : f.run = some outs ↔ f.Execution outs := by
  constructor
  · intro h
    unfold run at h
    cases e : f.trials.isEmpty <;> rw [e] at h
    · exact ⟨e,runs_iff.mp h⟩
    · cases h
  · intro h
    rw [run,h.present]
    exact h.steps.complete

theorem File.check_iff (f : File) (helper : Bool) :
    f.check helper = true ↔ f.helper = helper ∧ ∃ outs, f.Execution outs := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨used,seen⟩
    refine ⟨?_,?_⟩
    · cases eq : f.helper <;> cases helper <;> rw [eq] at used <;> first | rfl | cases used
    · cases run : f.run <;> rw [run] at seen
      · cases seen
      · exact ⟨_,run_iff.mp run⟩
  · rintro ⟨used,outs,ok⟩
    rw [used,run_iff.mpr ok]
    cases helper <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.PromiseLift

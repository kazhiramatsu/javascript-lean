import Test262PromiseSurfaceResult

/-!
Successful scripts have a matching trusted helper selection, at least one observation, and an empty job and unhandled-rejection list. Property probes are executed in order on the same store. An answer retains the ledger and callback references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open GeneratorMeta (Store guarded)
open Async (bind_some)

structure Answer where
  before : Start
  after : Store
  deriving Repr

def Answer.final (o : Answer) : Start :=
  {o.before with world := {o.before.world with heap := o.after}}

def File.accepts (f : File) (helper : Helpers) (s : Start) : Bool :=
  decide (f.required = helper) && decide (s.world.helpers = helper) &&
  f.hasTest && (f.probes.isEmpty || helper == .property) &&
  f.checks.all (Check.holds s) &&
  s.memory.tasks.queue.isEmpty && s.memory.tasks.unhandled.isEmpty

def File.run (f : File) (helper : Helpers) : Option Answer := do
  let s ← f.setup.begin (initial helper)
  guard (f.accepts helper s)
  let t ← PromiseSurface.run s s.world.heap f.probes
  return ⟨s,t⟩

def File.check (f : File) (helper : Helpers) := (f.run helper).isSome

structure File.Execution (f : File) (helper : Helpers) (o : Answer) : Prop where
  begin : f.setup.begin (initial helper) = some o.before
  accepted : f.accepts helper o.before = true
  effects : Steps o.before o.before.world.heap f.probes o.after

theorem File.run_iff {f : File} {helper : Helpers} {o : Answer} :
    f.run helper = some o ↔ f.Execution helper o := by
  constructor
  · intro ok
    unfold File.run at ok
    obtain ⟨s,init,ok⟩ := bind_some ok
    obtain ⟨_,yes,ok⟩ := bind_some ok
    obtain ⟨t,done,ok⟩ := bind_some ok
    cases ok
    exact ⟨init,guarded yes,steps_iff.mp done⟩
  · intro h
    unfold File.run
    apply thenSome h.begin
    apply thenSome (GeneratorMeta.entrust h.accepted)
    exact thenSome h.effects.complete rfl

theorem File.check_iff (f : File) (helper : Helpers) :
    f.check helper = true ↔ ∃ out, f.Execution helper out := by
  constructor
  · intro ok
    unfold check at ok
    cases e : f.run helper <;> rw [e] at ok
    · cases ok
    · exact ⟨_,run_iff.mp e⟩
  · rintro ⟨out,ok⟩
    rw [check,run_iff.mpr ok]
    rfl

theorem File.Execution.unique {f : File} {helper : Helpers} {a b : Answer}
    (x : f.Execution helper a) (y : f.Execution helper b) : a = b :=
  Option.some.inj ((run_iff.mpr x).symm.trans (run_iff.mpr y))

theorem every {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,more⟩ y m
      cases m with
      | head => exact head
      | tail _ m => exact more _ m
    · intro h
      exact ⟨h _ (.head _),fun _ m => h _ (.tail _ m)⟩

theorem empty {α : Type} (xs : List α) (ok : xs.isEmpty = true) : xs = [] := by
  cases xs <;> first | rfl | cases ok

end JsProof.Test262.PromiseSurface

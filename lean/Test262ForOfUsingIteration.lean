import Test262ForOfUsingDispose

/-!
Ordered finite iterator runs for pristine dense arrays. Every
iteration installs a new immutable binding and then saves a function
that closes over that address. Disposal does not destroy the address.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
open Lexical (Memory Closure Environment Slot Address)

structure Visit where
  ordinal : Nat
  resource : Nat
  captured : Address
  jobs : List (Async.Job Nat)
  deriving DecidableEq

def functionOf (old : Environment) (h : Memory) : Closure :=
  ⟨h.fresh old true,.returning⟩

def visit (kind : Hint) (n x : Nat) : Visit :=
  ⟨n,x,.iteration n,reactions kind n⟩

/-- AddDisposableResource on a fresh iteration environment precedes
InitializeReferencedBinding. The method belongs to the same object
as the captured value. -/
inductive Enter (kind : Hint) (old : Environment) (h : Memory) (x : Nat) :
    List Record → Memory → Closure → Prop
  | installed : add kind x (node kind x) [] = some stack →
      Enter kind old h x stack (h.bind true (value x)) (functionOf old h)

theorem enter_iff {kind old h x stack t f} :
    Enter kind old h x stack t f ↔ stack = [record kind x] ∧
      t = h.bind true (value x) ∧ f = functionOf old h := by
  constructor
  · intro ok
    cases ok with
    | installed addedOnce =>
      rw [added] at addedOnce
      exact ⟨(Option.some.inj addedOnce).symm,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact .installed (added ..)

/-- No new pull is allowed before disposing the previous singleton
stack, draining its method continuation and restoring the outer
environment. The empty branch represents one final done pull. -/
inductive History (kind : Hint) (old : Environment) :
    Memory → List Nat → Memory → List Closure → List Visit → Prop
  | done : History kind old h [] h [] []
  | step : Enter kind old h x stack t f →
      AsyncNamedScope.get (none::f.env) = some address →
      Dispose kind x h.locals.length stack jobs [] →
      History kind old t xs out fs seen →
      History kind old h (x::xs) out (f::fs)
        (⟨h.locals.length,x,address,jobs⟩::seen)

def events (kind : Hint) : Nat → List Nat → List Visit
  | _,[] => []
  | n,x::xs => visit kind n x :: events kind (n+1) xs

theorem next_length (h : Memory) (x : Nat) :
    (h.bind true (value x)).locals.length = h.locals.length + 1 := by
  rw [Memory.bind]
  exact List.length_append

theorem exact_history (kind old h xs) :
    History kind old h xs (Lexical.collect old true h (xs.map value)).1
      (Lexical.collect old true h (xs.map value)).2 (events kind h.locals.length xs) := by
  induction xs generalizing h with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.map_cons,Lexical.collect,events,← next_length h x]
    exact .step (enter_iff.mpr ⟨rfl,rfl,rfl⟩) rfl
      (cleanup_iff.mpr ⟨rfl,rfl,rfl⟩) (ih _)

theorem history_iff {kind old h xs t fs seen} :
    History kind old h xs t fs seen ↔
      (t,fs) = Lexical.collect old true h (xs.map value) ∧
      seen = events kind h.locals.length xs := by
  constructor
  · intro run
    induction run with
    | done => exact ⟨rfl,rfl⟩
    | @step h x stack next f address jobs xs out fs seen enter loc dispose _ ih =>
      obtain ⟨rfl,rfl,rfl⟩ := enter_iff.mp enter
      obtain ⟨_,rfl,_⟩ := cleanup_iff.mp dispose
      change some (.iteration h.locals.length) = some address at loc
      cases loc
      rw [List.map_cons,Lexical.collect,← ih.1,events,← next_length h x,← ih.2]
      exact ⟨rfl,rfl⟩
  · rintro ⟨vals,rfl⟩
    have ok := exact_history kind old h xs
    rw [← vals] at ok
    exact ok

end JsProof.Test262.ForOf.Using

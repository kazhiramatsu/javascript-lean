import Test262ClassicForLabelExact

/-!
Use the total ranked-counter evaluator without losing the location of environment copies. The operational loop copies once before the first test, and before executing each update. An escaping completion bypasses both actions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForContinue
open ClassicFor (Loop Execution Trace Tick)
open ClassicForLabel (Counter Span Falling)
open ForOf (Exit Scalar)

structure Plan (S : Type) where
  init : S → S
  copy : S → S
  test : S → Nat
  body : S → Exit × S
  increment : S → S
  labels : List String

variable {S : Type}

def Plan.counter (p : Plan S) : Counter S :=
  ⟨fun s => p.copy (p.init s),p.test,p.body,fun s => p.increment (p.copy s),p.labels⟩

def Plan.loop (p : Plan S) : Loop S where
  init s := (.ok (),p.init s)
  copy s := (.ok (),p.copy s)
  test := p.counter.machine.test
  body := p.body
  increment s := (.ok (),p.increment s)

def Plan.run (p : Plan S) (s : S) := p.counter.run s

theorem entry (p : Plan S) (s : S) : p.loop.enter s = p.counter.machine.enter s := rfl

theorem tick (p : Plan S) (v : Scalar) (s : S) :
    p.loop.step p.labels v s = p.counter.machine.step p.labels v s := by
  have next (e : Exit) (t : S) :
      p.loop.after p.labels v e t = p.counter.machine.after p.labels v e t := by
    rw [Loop.after,Loop.after]
    rfl
  cases b : p.body s with
  | mk e t =>
    change (if _ then (let (exit,u) := p.body s; p.loop.after p.labels v exit u)
      else _) = (if _ then (let (exit,u) := p.body s; p.counter.machine.after p.labels v exit u)
      else _)
    rw [b]
    dsimp only
    rw [next]

theorem transfer {p : Plan S} {n q r} (t : Trace p.counter.machine p.labels n q r) :
    Trace p.loop p.labels n q r := by
  induction t with
  | done => exact .done
  | next a _ ih =>
    exact .next (ClassicFor.tick_iff.mp ((tick p _ _).trans a.evaluate)) ih

theorem execution {p : Plan S} (falls : Falling p.counter) (s : S) :
    Execution p.loop p.labels (p.run s).tests s (p.run s).final := by
  obtain ⟨q,enter,tr⟩ := ClassicForLabel.execution falls s
  exact ⟨q,ClassicFor.begin_iff.mp ((entry p _).trans (ClassicFor.begin_iff.mpr enter)),transfer tr⟩

theorem remaining {k n : Nat} (positive : 0 < n - k) : n - (k+1) + 1 = n - k := by
  rw [← Nat.sub_sub,Nat.sub_add_cancel positive]

theorem test_iff (k n : Nat) : decide (0 < n - k) = true ↔ k < n := by
  rw [decide_eq_true_eq]
  refine ⟨?_,Nat.sub_pos_of_lt⟩
  intro pos
  exact Nat.not_le.mp (fun bad => by rw [Nat.sub_eq_zero_of_le bad] at pos;exact Nat.lt_irrefl _ pos)

end JsProof.Test262.ClassicForContinue

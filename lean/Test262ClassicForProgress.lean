import Test262ClassicForCost

/-!
Use arbitrary machine states to prove either sustained progress or
a finite countdown. The final state includes test side effects even
when the body never runs. A break or exception can stop at the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)

variable {S : Type} {m : Loop S} {labels : List String}
  {s : S} {prior : Scalar} {p q : Next S}

variable {r : Final S}

/-- A productive invariant supplies one more complete iteration in a
state satisfying the same invariant. No bounded evaluator call can
mistake such a loop for a completed Script. -/
def Productive (m : Loop S) (labels : List String) (I : S → Prop) : Prop :=
  ∀ state, I state → ∀ v, ∃ w t, Tick m labels v state (.more w t) ∧ I t

theorem Productive.forever {I : S → Prop} (h : Productive m labels I) (start : I s)
    (budget : Nat) : execute m labels budget (.more prior s) = none := by
  induction budget generalizing s prior with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,t,tick,alive⟩ := h s start prior
    rw [execute,tick.evaluate]
    exact ih alive

theorem Productive.no_exit {I : S → Prop} {t n} (h : Productive m labels I)
    (b : Begin m s (.more prior t)) (start : I t) :
    ¬Execution m labels n s r := by
  intro ran
  have hit := (ran.exact n).1.mpr (Nat.le_refl _)
  rw [run,begin_iff.mpr b,h.forever start] at hit
  cases hit

/-- An exact iteration counter gives a finite termination proof without
needing to unroll a proposed budget. It includes one final test. -/
structure Countdown (m : Loop S) (labels : List String) (I : Nat → Scalar → S → Prop)
    (r : Final S) : Prop where
  last : ∀ v t, I 0 v t → Tick m labels v t (.done r)
  next : ∀ n v t, I (n+1) v t → ∃ w u, Tick m labels v t (.more w u) ∧ I n w u

theorem Countdown.trace {I : Nat → Scalar → S → Prop} (h : Countdown m labels I r)
    {count} (current : I count prior s) : Trace m labels (count+1) (.more prior s) r := by
  induction count generalizing prior s with
  | zero => exact .next (h.last _ _ current) .done
  | succ n ih =>
    obtain ⟨_,_,tick,more⟩ := h.next n _ _ current
    exact .next tick (ih more)

theorem Countdown.cost {I : Nat → Scalar → S → Prop} (h : Countdown m labels I r)
    {count t} (b : Begin m s (.more prior t)) (start : I count prior t) :
    Execution m labels (count+1) s r :=
  ⟨_,b,h.trace start⟩

theorem false_guard {t u : S} {x : Objects.Value} (begin : Begin m s (.more prior t))
    (read : m.test t = (.ok x,u)) (no : truthy x = false) :
    Execution m labels 1 s ⟨.test,.normal (some prior),u⟩ :=
  ⟨_,begin,.next (.no read no) .done⟩

theorem early {t u w : S} {x : Objects.Value} {e : Exit}
    (begin : Begin m s (.more prior t))
    (read : m.test t = (.ok x,u)) (yes : truthy x = true)
    (body : m.body u = (e,w)) (endNow : e.continues labels = false) :
    Execution m labels 1 s ⟨.body,e.fill (some prior),w⟩ :=
  ⟨_,begin,.next (.stop read yes body endNow) .done⟩

end JsProof.Test262.ClassicFor

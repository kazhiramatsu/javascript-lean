import Test262ForOfCloseData

/-!
Successful profiles require passing every comparison and reaching
the expected surrounding completion. Exactly one invocation of next
occurs. A continuing trace that requires further steps cannot pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Close
open GeneratorMeta (unpack)

def Surround.accepts : Surround → Exit → Bool
  | .top,.normal _ => true
  | .label,.next (some name) _ => decide (name = "L")
  | .invoke,.leave .undef => true
  | .recover,.raised (.thrownNumber 0) => true
  | .expect .test,.raised (.test _) => true
  | .expect .typeError,.raised .typeError => true
  | _,_ => false

def Plan.start (p : Plan) := initialized p.producer

def Plan.eval (p : Plan) : Option (Final State) := do
  guard (approved (inspect p.start p.pre))
  pump (engine p) [] 1 .undef p.start

def Plan.checks (p : Plan) (r : Final State) :=
  inspect p.start p.pre ++ r.state.observed ++ inspect r.state p.post

def Plan.valid (p : Plan) (r : Final State) :=
  p.scope.accepts r.exit.finish && approved (p.checks r) && !p.post.isEmpty

theorem prepared {p : Plan} {r} (ran : p.eval = some r) :
    approved (inspect p.start p.pre) = true ∧ Execution (engine p) [] 1 .undef p.start r := by
  rw [Plan.eval] at ran
  cases h : approved (inspect p.start p.pre) with
  | false => rw [h] at ran; cases ran
  | true =>
    rw [h] at ran
    change pump (engine p) [] 1 .undef p.start = some r at ran
    rw [pump] at ran
    cases step : (engine p).step [] .undef p.start with
    | halt answer =>
      rw [step] at ran
      cases ran
      exact ⟨rfl,.halt step⟩
    | more => rw [step] at ran; cases ran

theorem last {p : Plan} {r} (ran : p.eval = some r) :
    Last (engine p) [] .undef p.start r := by
  obtain ⟨_,history⟩ := prepared ran
  obtain ⟨_,_,_,size,pre,result⟩ := history.effects
  cases pre with
  | zero => exact result
  | more => cases size

theorem every_seen {xs} (ok : approved xs = true) :
    ∀ x ∈ xs, (Completions.Scalar.num x.actual).datum =
      (Completions.Scalar.num x.probe.expected).datum := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    rw [approved,Bool.and_eq_true] at ok
    intro y hy
    cases hy with
    | head => exact numeric ok.1
    | tail _ mem => exact ih ok.2 _ mem

theorem accepts_all {p : Plan} {r} (ok : p.valid r = true) :
    p.scope.accepts r.exit.finish = true ∧ p.post ≠ [] ∧
      ∀ x ∈ p.checks r, (Completions.Scalar.num x.actual).datum =
        (Completions.Scalar.num x.probe.expected).datum := by
  rw [Plan.valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,?_,every_seen ok.1.2⟩
  intro bad
  rw [bad] at ok
  cases ok.2

theorem interior_count (s : State) (tests : List Probe) :
    (inspect s tests).length = tests.length := by
  induction tests with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem inspection_order (s : State) (tests : List Probe) :
    (inspect s tests).map Seen.probe = tests := by
  induction tests with
  | nil => rfl
  | cons x xs ih =>
    change x :: (inspect s xs).map Seen.probe = _
    rw [ih]

theorem failure_before_body {p : Plan} {r e}
    (ran : p.eval = some r) (err : r.why = .protocol e) :
    r.exit = .raised e ∧ pull p.producer p.start = (.failed e,r.state) := by
  have final := last ran
  rw [Last,err] at final
  exact ⟨final.2,final.1⟩

theorem closed_after_body {p : Plan} {r pending}
    (ran : p.eval = some r) (closed : r.why = .closed pending) :
    ∃ x t e u, pull p.producer p.start = (.item x,t) ∧
      doBody p x t = (e,u) ∧ e.continues [] = false ∧ pending = e.fill (some .undef) ∧
      (CleanupFor p.producer).close pending u = (r.exit,r.state) := by
  have final := last ran
  rw [Last,closed] at final
  exact final

end JsProof.Test262.ForOf.Close

import Test262ThrowValueLaws

/-!
ES2025 §14.6.2. An abrupt condition propagates the exception and its current state. Only the selected branch can run. The missing else is represented by the empty action, whose empty value is updated to undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFlow
open GeneratorMeta (unpack repack)
abbrev Test (S V : Type) := S → Option (Except V V × S)

variable {S V : Type}

def condition (undef : V) (truth : V → Bool) (test : Test S V) (yes no : Action S V) :
    Action S V := fun s => do
  let (r,t) ← test s
  match r with
  | .error x => pure (.thrown x,t)
  | .ok x =>
    let selected := if truth x then yes else no
    pure (restore undef (← selected t))

inductive Conditional (undef : V) (truth : V → Bool) (test : Test S V)
    (yes no : Action S V) (s : S) : Outcome S V → Prop where
  | failed : test s = some (.error x,t) → Conditional undef truth test yes no s (.thrown x,t)
  | left : test s = some (.ok x,t) → truth x = true → yes t = some result →
      Conditional undef truth test yes no s (restore undef result)
  | right : test s = some (.ok x,t) → truth x = false → no t = some result →
      Conditional undef truth test yes no s (restore undef result)

variable {undef : V} {truth : V → Bool} {test : Test S V} {yes no : Action S V}
  {s t : S} {x : V} {out : Outcome S V}

theorem condition_iff :
    condition undef truth test yes no s = some out ↔
    Conditional undef truth test yes no s out := by
  constructor
  · intro h
    obtain ⟨⟨r,w⟩,hit,ok⟩ := unpack h
    cases r with
    | error e => cases ok;exact .failed hit
    | ok a =>
      obtain ⟨result,branch,last⟩ := unpack ok
      cases last
      cases eq : truth a with
      | true =>
        rw [ite_eq_left eq] at branch
        exact .left hit eq branch
      | false =>
        rw [ite_eq_right (by rw [eq];exact Bool.false_ne_true)] at branch
        exact .right hit eq branch
  · intro proof
    cases proof with
    | failed hit => exact repack hit rfl
    | left hit good ran =>
      rename_i result
      refine repack hit (repack (x := result) ?_ ?_)
      · rw [ite_eq_left good];exact ran
      · rfl
    | right hit bad ran =>
      rename_i result
      refine repack hit (repack (x := result) ?_ ?_)
      · rw [ite_eq_right (by rw [bad];exact Bool.false_ne_true)];exact ran
      · rfl

theorem Conditional.unique {other} (a : Conditional undef truth test yes no s out)
    (b : Conditional undef truth test yes no s other) : out = other :=
  Option.some.inj ((condition_iff.mpr a).symm.trans (condition_iff.mpr b))

theorem condition_failed (hit : test s = some (.error x,t)) :
    condition undef truth test yes no s = some (.thrown x,t) :=
  condition_iff.mpr (.failed hit)

theorem no_else (hit : test s = some (.ok x,t)) (miss : truth x = false) :
    condition undef truth test yes empty s = some (.normal (some undef),t) :=
  condition_iff.mpr (.right (result := (.normal none,t)) hit miss rfl)

theorem selected_empty (hit : test s = some (.ok x,t)) (good : truth x = true)
    (ran : yes t = some (.normal none,u)) :
    condition undef truth test yes no s = some (.normal (some undef),u) :=
  condition_iff.mpr (.left (result := (.normal none,u)) hit good ran)

theorem short_left (hit : test s = some (.ok x,t)) (good : truth x = true)
    (other : Action S V) :
    condition undef truth test yes no s = condition undef truth test yes other s := by
  unfold condition
  rw [hit]
  simp only [bind,Option.bind,good,ite_true]

end JsProof.Test262.TryFlow

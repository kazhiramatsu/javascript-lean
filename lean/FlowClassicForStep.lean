import FlowClassicForPort

/-!
Initialization runs at most once. The first iteration environment is
created before testing. Subsequent copies occur after a normal body or
a continue aimed at this loop, before the increment expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear (Code effect sequence)
open ClassicFor (Phase Loop Final Next)
open ForOf (Exit Fault Scalar)
variable {S A : Type}
variable {a : Actions S} {m : Loop S} {labels : List String}
  {s t u : S} {q : Head} {prior : Scalar} {n k : Nat} {r : Final S}


def bindPhase (phase : Phase) (op : Code S (Except Fault A))
    (next : A → Code S Head) : Code S Head :=
  op.bind fun r => match r with
    | .error err => .done (.inl (phase,.raised err))
    | .ok val => next val

def enter (a : Actions S) : Code S Head :=
  bindPhase .init a.init fun _ =>
    bindPhase .copy a.copy fun _ => .done (.inr .undef)

def advance (a : Actions S) (prior : Scalar) : Code S Head :=
  bindPhase .copy a.copy fun _ =>
    bindPhase .increment a.increment fun _ => .done (.inr prior)

def after (a : Actions S) (labels : List String) (prior : Scalar) (e : Exit) :=
  if e.continues labels then advance a (e.carried prior)
  else .done (.inl (.body,e.fill (some prior)))

def step (a : Actions S) (labels : List String) (prior : Scalar) : Code S Head :=
  bindPhase .test a.test fun val =>
    if Objects.Properties.truthy val then a.body.bind (after a labels prior)
    else .done (.inl (.test,.normal (some prior)))

theorem enter_eq (h : Models a m) (s : S) : effect (enter a) s = some (split (m.enter s)) := by
  rw [enter,bindPhase,sequence,h.init,Loop.enter]
  rcases m.init s with ⟨why,t⟩
  cases why with
  | error => rfl
  | ok =>
    dsimp only [Bind.bind,Option.bind]
    rw [bindPhase,sequence,h.copy,Loop.clone]
    rcases m.copy t with ⟨c,u⟩
    cases c <;> rfl

theorem advance_eq (h : Models a m) (prior : Scalar) (s : S) :
    effect (advance a prior) s = some (split (m.advance prior s)) := by
  rw [advance,bindPhase,sequence,h.copy,Loop.advance]
  rcases m.copy s with ⟨why,t⟩
  cases why with
  | error => rfl
  | ok =>
    dsimp only [Bind.bind,Option.bind]
    rw [bindPhase,sequence,h.increment]
    rcases m.increment t with ⟨c,u⟩
    cases c <;> rfl

theorem after_eq (h : Models a m) (labels : List String) (prior : Scalar) (e : Exit) (s : S) :
    effect (after a labels prior e) s = some (split (m.after labels prior e s)) := by
  rw [after,Loop.after]
  cases e.continues labels
  · rfl
  · exact advance_eq h _ _

theorem step_eq (h : Models a m) (labels : List String) (prior : Scalar) (s : S) :
    effect (step a labels prior) s = some (split (m.step labels prior s)) := by
  rw [step,bindPhase,sequence,h.test,Loop.step]
  rcases m.test s with ⟨why,t⟩
  cases why with
  | error => rfl
  | ok val =>
    dsimp only [Bind.bind,Option.bind]
    cases Objects.Properties.truthy val with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,sequence,h.body]
      exact after_eq h _ _ _ _

theorem enter_iff (h : Models a m) :
    effect (enter a) s = some (q,t) ↔ ClassicFor.Begin m s (join q t) := by
  rw [enter_eq h,is_next,ClassicFor.begin_iff]

theorem step_iff (h : Models a m) :
    effect (step a labels prior) s = some (q,t) ↔ ClassicFor.Tick m labels prior s (join q t) := by
  rw [step_eq h,is_next,ClassicFor.tick_iff]

end JsProof.Test262.ClassicForComposition

import FlowLinearRecurrenceCut
import Test262ClassicForCost

/-!
Phase interfaces for a traditional for loop. Every instruction carries
its own poststate, including init, per-iteration bindings and increment
on a thrown completion. No phase reads the result of the whole loop.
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
abbrev Answer := Phase × Exit
abbrev Head := Flow.LinearRecurrence.Decision Answer Scalar
variable {S A : Type}


structure Actions (S : Type) where
  init : Code S (Except Fault Unit)
  copy : Code S (Except Fault Unit)
  test : Code S (Except Fault Objects.Value)
  body : Code S Exit
  increment : Code S (Except Fault Unit)

structure Models (a : Actions S) (m : Loop S) : Prop where
  init : ∀ s, effect a.init s = some (m.init s)
  copy : ∀ s, effect a.copy s = some (m.copy s)
  test : ∀ s, effect a.test s = some (m.test s)
  body : ∀ s, effect a.body s = some (m.body s)
  increment : ∀ s, effect a.increment s = some (m.increment s)

def perform (op : S → A × S) : Code S A :=
  .read fun s =>
    let (r,t) := op s
    .write t (.done r)

theorem perform_eq (op : S → A × S) (s : S) :
    effect (perform op) s = some (op s) := rfl

def actions (m : Loop S) : Actions S where
  init := perform m.init
  copy := perform m.copy
  test := perform m.test
  body := perform m.body
  increment := perform m.increment

theorem models (m : Loop S) : Models (actions m) m :=
  ⟨perform_eq _,perform_eq _,perform_eq _,perform_eq _,perform_eq _⟩

def split : Next S → Head × S
  | .done r => (.inl (r.phase,r.exit),r.state)
  | .more prior state => (.inr prior,state)

def join : Head → S → Next S
  | .inl (phase,exit),s => .done ⟨phase,exit,s⟩
  | .inr prior,s => .more prior s

theorem join_split (p : Next S) : join (split p).1 (split p).2 = p := by
  cases p <;> rfl

theorem split_join (q : Head) (s : S) : split (join q s) = (q,s) := by
  cases q <;> rfl

theorem is_next {p : Next S} {q : Head} {s : S} :
    some (split p) = some (q,s) ↔ p = join q s := by
  constructor
  · intro h
    have eq := Option.some.inj h
    exact (join_split p).symm.trans (congrArg (fun r => join r.1 r.2) eq)
  · rintro rfl; exact congrArg some (split_join ..)

end JsProof.Test262.ClassicForComposition

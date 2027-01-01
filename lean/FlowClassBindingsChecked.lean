import FlowClassBindingsRun

/-! The executable checker places a stronger condition on assertion
    operands than the report relation. In particular, a closure's
    captured action is not an object identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

def comparable : V → Prop
  | .scalar _ | .constructor | .errorObject => True
  | .closure _ | .parent .. => False

def supported : Observation → Prop
  | .same a b => comparable a ∧ comparable b ∧ ClassBindings.same a b = true
  | _ => True

def Supported : List Observation → Prop
  | [] => True
  | o::os => supported o ∧ Supported os

theorem compared {x y} (ok : ClassBindings.same x y = true) : supported (.same x y) := by
  obtain rfl := identical ok
  cases x with
  | scalar | constructor | errorObject => exact ⟨trivial,trivial,ok⟩
  | _ => cases ok

theorem checked_item {s op e} (ok : Post.run s op = some e) : Supported e.event.toList := by
  cases op with
  | alias =>
    rw [Post.run] at ok
    obtain ⟨_,_,rest⟩ := Defaults.splitBind ok
    obtain ⟨_,_,last⟩ := Defaults.splitBind rest
    cases last
    trivial
  | write =>
    rw [Post.run] at ok
    obtain ⟨_,_,last⟩ := Defaults.splitBind ok
    cases last
    trivial
  | call | throws =>
    rw [Post.run] at ok
    obtain ⟨⟨answer,_⟩,_,rest⟩ := Defaults.splitBind ok
    cases answer <;> cases rest
    first | exact ⟨trivial,trivial⟩ | trivial
  | same =>
    rw [Post.run] at ok
    obtain ⟨_,_,rest⟩ := Defaults.splitBind ok
    obtain ⟨_,_,last⟩ := Defaults.splitBind rest
    split at last
    · rename_i eq
      cases last
      exact ⟨compared eq,trivial⟩
    · cases last

theorem checked_posts {s xs r} (ok : posts s xs = some r) : Supported r.events := by
  induction xs generalizing s r with
  | nil => cases ok; trivial
  | cons x xs ih =>
    rw [posts] at ok
    obtain ⟨item,one,more⟩ := Defaults.splitBind ok
    obtain ⟨_,ran,last⟩ := Defaults.splitBind more
    cases last
    have first := checked_item one
    have tail := ih ran
    dsimp only
    cases e : item.event with
    | none => exact tail
    | some o =>
      rw [e] at first
      exact ⟨first.1,tail⟩

theorem checked_output {p out} (ok : Program.execute p = some out) :
    ∃ t, Execution p out t ∧ Supported out := by
  obtain ⟨t,trace⟩ := execution_iff.mpr (evaluated ok)
  refine ⟨t,trace,?_⟩
  cases p with
  | early => rw [(early_run.mp trace).2.2.2]; exact ⟨trivial,trivial⟩
  | definition =>
    rw [Program.execute] at ok
    obtain ⟨r,ran,last⟩ := Defaults.splitBind ok
    cases last
    rw [Definition.run] at ran
    obtain ⟨_,_,rest⟩ := Defaults.splitBind ran
    obtain ⟨_,_,rest⟩ := Defaults.splitBind rest
    obtain ⟨_,_,rest⟩ := Defaults.splitBind rest
    obtain ⟨_,checked,last⟩ := Defaults.splitBind rest
    cases last
    exact checked_posts checked

theorem closure_boundary {s : State} {x f} (found : s.outside x = some (.closure f)) :
    let q : Query := ⟨false,.read x⟩
    let event := Observation.same (.closure f) (.closure f)
    Observed s (.same q q) ⟨s,some event⟩ ∧
      Post.run s (.same q q) = none ∧ ¬ supported event := by
  have eq : Query.eval s ⟨false,.read x⟩ = some (.closure f) := by
    dsimp only [Query.eval,Term.eval]
    rw [found]
    rfl
  refine ⟨.same eq eq,?_,fun bad => bad.1⟩
  dsimp only [Post.run]
  rw [eq]
  rfl

end JsProof.Test262.ClassBindings.BindingFlow

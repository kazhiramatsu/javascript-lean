import Test262TypedArrayOrdinaryRules

/-! A checked history has an actual ordinary effect at each property
step, the right completion and the exact state available to the next
step. A successful detach leaves descriptors and getter logs intact. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects TypedArrayIndex
open Values (Text)

inductive Step (arg : Text) (h : Store) : Action → Store → Prop where
  | detach : h.extra.detached = false → Step arg h .detach (detach h)
  | property : Effect h (base parent) (ref.get arg) op (expected,t) →
      Step arg h (.property parent ref op expected) t

inductive Steps (arg : Text) : Store → List Action → Store → Prop where
  | nil : Steps arg h [] h
  | cons : Step arg h a t → Steps arg t rest u → Steps arg h (a :: rest) u

variable {arg : Text} {h t u : Store} {a : Action} {actions : List Action}

theorem step_iff : step arg h a = some t ↔ Step arg h a t := by
  constructor
  · intro ok
    cases a with
    | detach =>
      rw [step] at ok
      cases off : h.extra.detached with
      | true => rw [off] at ok;cases ok
      | false => rw [off] at ok;cases ok;exact .detach off
    | property parent ref op expected =>
      obtain ⟨⟨out,post⟩,effect,eq⟩ := Assign.bind_some_iff.mp ok
      change (if out = expected then some post else none) = some t at eq
      by_cases same : out = expected
      · rw [ite_eq_left same] at eq
        cases same
        cases eq
        exact .property (effect_iff.mp effect)
      rw [ite_eq_right same] at eq
      cases eq
  · intro ok
    cases ok with
    | detach live => rw [step,live];rfl
    | property effect =>
      rw [step,effect.run]
      change (if _ then _ else _) = _
      rw [ite_eq_left rfl]

theorem steps_iff : run arg h actions = some t ↔ Steps arg h actions t := by
  constructor
  · intro ok
    induction actions generalizing h with
    | nil => cases ok;exact .nil
    | cons a rest ih =>
      obtain ⟨_,one,more⟩ := Assign.bind_some_iff.mp ok
      exact .cons (step_iff.mp one) (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | cons one _ ih => rw [run,step_iff.mpr one];exact ih

theorem Steps.unique (first : Steps arg h actions t) (second : Steps arg h actions u) :
    t = u := Option.some.inj ((steps_iff.mpr first).symm.trans (steps_iff.mpr second))

theorem Steps.append (first : Steps arg h actions t) (second : Steps arg t rest u) :
    Steps arg h (actions ++ rest) u := by
  induction first with
  | nil => exact second
  | cons one _ ih => exact .cons one (ih second)

theorem detached (before : h.extra.detached = false) :
    Step arg h .detach (detach h) ∧ (detach h).nodes = h.nodes ∧
    (detach h).extra.trace = h.extra.trace ∧ (detach h).extra.detached = true :=
  ⟨.detach before,rfl,rfl,rfl⟩

end JsProof.Test262.TypedArrayOrdinary

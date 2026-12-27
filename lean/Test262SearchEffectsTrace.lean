import Test262SearchEffectsExec

/-! Small-step decomposition of hook effects. An abrupt step records its
own result and heap, with the entire unexecuted suffix unconstrained.
A completed prefix can be factored out even when later execution fails. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects

inductive Acts : Realm → List Action → Outcome State Unit → Prop where
  | done : Acts h [] (.normal (),h)
  | normal : a.run h = some (.normal (),t) → Acts t rest out → Acts h (a :: rest) out
  | typeError : a.run h = some (.typeError,t) → Acts h (a :: rest) (.typeError,t)
  | thrown : a.run h = some (.throwValue e,t) → Acts h (a :: rest) (.throwValue e,t)

variable {h t u : Realm} {out other : Outcome State Unit} {steps rest : List Action}
  {e : V} {a : Action}

theorem Acts.run (proof : Acts h steps out) : actions h steps = some out := by
  induction proof with
  | done => rfl
  | normal hit _ ih => rw [actions,hit]; exact ih
  | typeError hit | thrown hit => rw [actions,hit]; rfl

theorem actions_iff : actions h steps = some out ↔ Acts h steps out := by
  refine ⟨?_,Acts.run⟩
  intro ok
  induction steps generalizing h with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    rw [actions] at ok
    obtain ⟨⟨result,t⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError => cases tail; exact .typeError hit
    | throwValue => cases tail; exact .thrown hit
    | normal x => cases x; exact .normal hit (ih tail)

theorem Acts.deterministic (left : Acts h steps out) (right : Acts h steps other) : out = other :=
  Option.some.inj (left.run.symm.trans right.run)

theorem after_prefix (ok : actions h steps = some (.normal (),t)) (suffix : List Action) :
    actions h (steps ++ suffix) = actions t suffix := by
  induction steps generalizing h with
  | nil => cases ok; rfl
  | cons first tail ih =>
    rw [actions] at ok
    obtain ⟨⟨result,next⟩,hit,remaining⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal =>
      rw [List.cons_append,actions,hit]
      exact ih remaining
    | _ => cases remaining

theorem prefix_committed (before : Acts h steps (.normal (),t))
    (failure : a.run t = some (.throwValue e,u)) (suffix : List Action) (receiver : V) (last : End) :
    Program.run h receiver ⟨steps ++ a :: suffix,last⟩ = some (.throwValue e,u) := by
  apply Program.stop
  rw [after_prefix before.run]
  exact actions_stop failure _

theorem explicit_throw (before : Acts h steps (.normal (),t))
    (failure : Fault) (receiver : V) :
    Program.run h receiver ⟨steps,.fail failure⟩ = some (raised t failure) := by
  unfold Program.run
  dsimp only
  rw [before.run]
  rfl

theorem install_before_return {base : Term} {k : Key} {p : Program} {config : Option Bool}
    (created : define h ⟨base,k,.getter (.simple p),config⟩ = some t)
    (rest : Program) (receiver : V) :
    Body.run h receiver (.install base k p config rest) = rest.run t receiver := by
  rw [Body.run,created]
  rfl

theorem recorded {id : ObjectId} {receiver : V} {result : Outcome State V}
    (ok : user h id receiver = some result) :
    ∃ body, findBody h id = some body ∧
      body.run (note h id receiver) receiver = some result ∧
      (note h id receiver).extra.calls = (id,receiver) :: h.extra.calls := by
  obtain ⟨body,found,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨body,found,ran,rfl⟩

end JsProof.Test262.SearchEffects

import FlowClassCreateInput

/-! The binding and the successful-object registry are changed only
    after successful creation. Failure instead records the error that
    actually escaped and the world that survived it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreate.CreateFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)

def update (x : String) (v : V) : Code Unit :=
  .read fun h =>
  fetch (h.extra.update x v) fun s =>
  .write {h with extra := s} (.done ())

theorem updated (x v h) : effect (update x v) h = (assign h x v).map receipt := by
  rw [update,effect,assign]
  cases h.extra.update x v <;> rfl

def note (event : Event) : Code Unit :=
  .read fun h => .write (record h event) (.done ())

def store (a : Input) (dest : Option String) : Answer → Code Unit
  | .normal (.object id) =>
    .read fun h =>
    (note (event a (.normal (.object id),h))).bind fun _ =>
    .read fun t =>
    .write {t with extra := {t.extra with created := id::t.extra.created}} <|
    match dest with
    | none => .done ()
    | some x => update x (.object id)
  | _ => .blocked "expected a new object"

theorem stored (a dest c h) :
    effect (store a dest c) h = (storeResult a dest (c,h)).map receipt := by
  cases c with
  | normal v =>
    cases v with
    | object id =>
      cases dest with
      | some x => exact updated x (.object id) _
      | none => rfl
    | _ => rfl
  | _ => rfl

def successful (dest : Option String) (spec : Create) : Code Unit :=
  (prepare spec).bind fun a => (create a).bind (store a dest)

theorem successful_effect (dest spec h) :
    effect (successful dest spec) h = (phase h (.create dest spec)).map receipt := by
  rw [successful,phase]
  refine Flow.Linear.Framed.then_cmd (prepared spec h) ?_
  intro a
  rw [sequence,created_effect]
  cases started a with
  | none => rfl
  | some p => exact stored a dest p.1 p.2

def failure (expected : Bool) (dest : Option String) (spec : Create) : Code Unit :=
  .read fun h =>
  insist (live h dest) <|
  (prepare spec).bind fun a =>
  (create a).bind fun result =>
  .read fun t =>
  insist (expectedError expected (result,t)) <|
    (note (event a (result,t))).bind fun _ => note (.caught expected)

theorem failure_effect (expected dest spec h) :
    effect (failure expected dest spec) h = (phase h (.throws expected dest spec)).map receipt := by
  rw [failure,effect,phase]
  cases live h dest with
  | false => rfl
  | true =>
    rw [show (guard true : Option Unit) = some () from rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some,insist]
    rw [ite_eq_left rfl]
    refine Flow.Linear.Framed.then_cmd (prepared spec h) ?_
    intro a
    rw [sequence,created_effect]
    cases started a with
    | none => rfl
    | some p =>
      rcases p with ⟨result,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect]
      cases expectedError expected (result,t) <;> rfl

end JsProof.Test262.ObjectCreate.CreateFlow

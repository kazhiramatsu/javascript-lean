import FlowClassLineageTerm

/-! Function declarations create objects before execution.
    Class declarations reserve a name whose constructor is generated
    only at the corresponding statement. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def bindLocal (x : String) (v : V) : Code Unit :=
  .read fun h => .write (put h x v) (.done ())

def declareOne : Command → Code Unit
  | .function x kind => .read fun h =>
    insist (availableName h x) ((generate kind).bind (bindLocal x))
  | .declare x _ => .read fun h =>
    insist (availableName h x) (bindLocal x .undef)
  | .subclass x => .read fun h =>
    insist (availableName h x) <|
    .write {h with extra := {h.extra with classes := x::h.extra.classes}} (.done ())
  | _ => .done ()

theorem declared (cmd h) :
    effect (declareOne cmd) h = (declare h cmd).map receipt := by
  cases cmd with
  | function x k =>
    dsimp only [declareOne,effect,declare]
    cases availableName h x <;> rfl
  | declare x v =>
    dsimp only [declareOne,effect,declare]
    cases availableName h x <;> rfl
  | subclass x =>
    dsimp only [declareOne,effect,declare]
    cases availableName h x <;> rfl
  | _ => rfl

def rebind (x : String) (e : Term) : Code Unit :=
  .read fun h =>
  insist (lookup h x).isSome ((value e).bind (save x))

theorem rebind_effect (x e h) :
    effect (rebind x e) h = (step h (.assign x e)).map receipt := by
  rw [rebind,effect,step]
  cases (lookup h x).isSome with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,sequence,value_effect]
    cases normal h e with
    | none => rfl
    | some p => cases p; exact save_effect _ _ _

def replace (x : String) (e : Term) : Code Unit :=
  .read fun h =>
  fetch (lookup h x) fun
    | .object i =>
      insist (function h i).isSome <|
      (value e).bind fun v =>
      insist (decide (v ≠ .object globalId)) (store i (key "prototype") v)
    | _ => .blocked "constructor required"

theorem replace_effect (x e h) :
    effect (replace x e) h = (replacePrototype h x e).map receipt := by
  rw [replace,effect,replacePrototype]
  cases lookup h x with
  | none => rfl
  | some fn =>
    cases fn with
    | object i =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases (function h i).isSome with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,sequence,value_effect]
        cases normal h e with
        | none => rfl
        | some p =>
          rcases p with ⟨v,t⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          by_cases valid : v ≠ .object globalId
          · rw [decide_eq_true valid]
            rw [show (guard (v ≠ .object globalId) : Option Unit) = some () by
              unfold guard; rw [ite_eq_left valid]; rfl]
            exact stored i (key "prototype") v t
          · rw [decide_eq_false valid]
            rw [show (guard (v ≠ .object globalId) : Option Unit) = none by
              unfold guard; rw [ite_eq_right valid]; rfl]
            rfl
    | _ => rfl

end JsProof.Test262.ObjectLineage.LineageFlow

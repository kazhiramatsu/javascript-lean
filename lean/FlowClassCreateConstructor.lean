import FlowClassCreateLookup

/-! Ordinary construction resolves a supported function and reads
    newTarget.prototype. Arguments objects are registered by identity. -/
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

def newObject (i : ObjectId) : Code V :=
  (get i (key "prototype")).bind fun
    | .normal (.object proto) =>
      insist (proto != globalId) (object {prototype := some proto})
    | _ => .blocked "expected a prototype object"

def construct (ctor : String) (args : List V) : Code V :=
  if (builtin ctor).isSome then fetch (built ctor args) object
  else insist args.isEmpty <|
    .read fun h => fetch (h.extra.lookup ctor) fun
      | .object i =>
        fetch (h.extra.callback i) fun
          | .sum | .leaf .empty => newObject i
          | _ => .blocked "unsupported constructor body"
      | _ => .blocked "missing constructor"

theorem instance_effect (i h) :
    effect (newObject i) h =
      (do
        let (.normal (.object proto),t) ←
          Objects.get hooks.call h i (key "prototype") (.object i) h.nodes.length | none
        guard (proto != globalId)
        return allocate t {prototype := some proto}) := by
  rw [newObject,sequence,get_effect]
  cases Objects.get hooks.call h i (key "prototype") (.object i) h.nodes.length with
  | none => rfl
  | some pair =>
    rcases pair with ⟨x,t⟩
    cases x with
    | normal v =>
      cases v with
      | object proto =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases proto != globalId <;> rfl
      | _ => rfl
    | _ => rfl

theorem construct_effect (ctor args h) :
    effect (construct ctor args) h = construction h ctor args := by
  rw [construct,construction]
  cases (builtin ctor).isSome with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    cases built ctor args <;> rfl
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    cases args.isEmpty with
    | false => rfl
    | true =>
      dsimp only [insist,Option.bind_eq_bind]
      rw [ite_eq_left rfl,effect,show (guard true : Option Unit) = some () from rfl]
      dsimp only [Option.bind_some]
      cases h.extra.lookup ctor with
      | none => rfl
      | some v =>
        cases v with
        | object i =>
          dsimp only [fetch,Option.bind_some]
          cases h.extra.callback i with
          | none => rfl
          | some b =>
            cases b with
            | sum => exact instance_effect i h
            | leaf f => cases f with
              | empty => exact instance_effect i h
              | _ => rfl
            | _ => rfl
        | _ => rfl

def argumentsValue : Code V :=
  (make ordinary).bind fun i =>
  .read fun h =>
  .write {h with extra := {h.extra with arguments := i::h.extra.arguments}} (.done (.object i))

theorem arguments_value (h) :
    effect argumentsValue h = some (argumentsObject h) := by rfl

end JsProof.Test262.ObjectCreate.CreateFlow

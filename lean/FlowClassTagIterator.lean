import FlowClassTagBuild

/-! Resolve the actual prototype or iterator method through Get.
    Check the iterator method's identity before allocating its result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def withPrototype (fn : ObjectId) : Code V :=
  .read fun h =>
  insist (decide (shape h fn = .lambda .generator)) <|
  (plain fn (key "prototype") (.object fn)).bind fun
    | .normal (.object proto) =>
      (note (.callback fn .undef [])).bind fun _ => create {prototype := some proto}
    | _ => .blocked "missing generator prototype"

def generatorObject (x : String) : Code V :=
  (variableAt x).bind fun
    | .object fn => withPrototype fn
    | _ => .blocked "generator function required"

theorem generator_effect (x h) : effect (generatorObject x) h = generator h x := by
  have seen := variable_effect x h
  unfold Reads at seen
  rw [generatorObject,sequence,seen,generator]
  cases lookup h x with
  | none => rfl
  | some v =>
    cases v with
    | object fn =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,withPrototype,effect]
      cases decide (shape h fn = .lambda .generator) with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,sequence,plain_effect]
        cases Objects.get call h fn (key "prototype") (.object fn) h.nodes.length with
        | none => rfl
        | some pair =>
          rcases pair with ⟨reply,t⟩
          cases reply with
          | normal v => cases v <;> rfl
          | _ => rfl
    | _ => rfl

def iteratorObject (v : V) : Code V :=
  (object .valueOf v).bind fun
    | .object id =>
      .read fun t =>
      fetch (iteratorMethod (shape t id)) fun pair =>
      (plain id iteratorKey v).bind fun
        | .normal (.object fn) =>
          insist (fn == pair.1) <|
          (note (.callback fn v [])).bind fun _ => create {prototype := some pair.2}
        | _ => .blocked "iterator method required"
    | _ => .blocked "receiver could not be boxed"

theorem iterator_effect (v h) : effect (iteratorObject v) h = iterate h v := by
  rw [iteratorObject,sequence,object_effect,iterate]
  cases objectCall h .valueOf v with
  | none => rfl
  | some p =>
    rcases p with ⟨boxed,t⟩
    cases boxed with
    | object id =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      cases iteratorMethod (shape t id) with
      | none => rfl
      | some pair =>
        rcases pair with ⟨method,proto⟩
        dsimp only [fetch,Option.bind_some]
        rw [sequence,plain_effect]
        cases Objects.get call t id iteratorKey v t.nodes.length with
        | none => rfl
        | some pair =>
          rcases pair with ⟨reply,u⟩
          cases reply with
          | normal value =>
            cases value with
            | object fn =>
              dsimp only [Option.bind_eq_bind,Option.bind_some]
              cases fn == method <;> rfl
            | _ => rfl
          | _ => rfl
    | _ => rfl

end JsProof.Test262.ObjectTag.TagFlow

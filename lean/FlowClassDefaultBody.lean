import FlowClassDefaultWrites

/-! Base construction first gets the prototype of the actual new
    target. Constructor actions receive the fresh object and the
    original list of arguments, and their output can replace this. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassDefault.DefaultFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def check (self : ObjectId) (name : String) : Code Unit :=
  .read fun h =>
  fetch (ObjectBox.lookup h name) fun
    | .object id =>
      fetch (prototypeOf h (.object self)) fun actual =>
        insist (decide (ObjectBox.read h id (key "prototype") = some actual)) (.done ())
    | _ => .blocked "missing owner"

theorem check_effect (self name h) :
    effect (check self name) h = (checkOwner h self name).map fun v => (v,h) := by
  rw [check,effect,checkOwner]
  cases ObjectBox.lookup h name with
  | none => rfl
  | some v =>
    cases v with
    | object id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases prototypeOf h (.object self) with
      | none => rfl
      | some actual =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases decide (ObjectBox.read h id (key "prototype") = some actual) <;> rfl
    | _ => rfl

def retain (self : ObjectId) (act : Code Unit) : Code ObjectId :=
  act.bind fun _ => .done self

theorem retain_effect {act : Code Unit} {h} {result : Option World}
    (ok : effect act h = result.map (fun t => ((),t))) (self) :
    effect (retain self act) h = (do return (self, ← result)) := by
  rw [retain,sequence,ok]
  cases result <;> rfl

def body (self : ObjectId) (args : List V) : Body → Code ObjectId
  | .empty => .done self
  | .giveObj => .read fun h => fetch (ObjectBox.lookup h "obj") fun
    | .object id => .done id
    | _ => .blocked "missing replacement object"
  | .capture keep => retain self (storeArgs self args keep)
  | .field name => retain self (field self name (argument args))
  | .pair =>
    (field self "x" (argument args)).bind fun _ =>
      retain self (field self "y" (argument args.tail))
  | .count => retain self (bump "calls")
  | .inside owner =>
    (check self owner).bind fun _ => retain self (bump "count")

theorem body_effect (self args code h) :
    effect (body self args code) h = Body.run h self args code := by
  cases code with
  | empty => rfl
  | giveObj =>
    rw [body,effect,Body.run]
    cases ObjectBox.lookup h "obj" with
    | none => rfl
    | some v => cases v <;> rfl
  | capture keep => exact retain_effect (args_effect self args keep h) self
  | field k => exact retain_effect (field_effect self k (argument args) h) self
  | count => exact retain_effect (bump_effect "calls" h) self
  | pair =>
    rw [body,sequence,field_effect,Body.run]
    cases putField h self "x" (argument args) with
    | none => rfl
    | some t => exact retain_effect (field_effect self "y" (argument args.tail) t) self
  | inside owner =>
    rw [body,sequence,check_effect,Body.run]
    cases checkOwner h self owner with
    | none => rfl
    | some _ => exact retain_effect (bump_effect "count" h) self

def constructBase (code : Body) (args : List V) (target : ObjectId) : Code ObjectId :=
  .read fun h =>
  (Flow.OrdinaryAccess.get noCalls target (key "prototype") (.object target) h.nodes.length).bind fun
    | .normal (.object proto) =>
      (make {prototype := some proto}).bind fun self => body self args code
    | _ => .blocked "invalid class prototype"

theorem base_effect (code args target h) :
    effect (constructBase code args target) h = base code h args target := by
  unfold constructBase base
  rw [effect,sequence,effect_of_implements (Flow.OrdinaryAccess.get_iff no_calls ..)]
  cases Objects.get plain.calls h target (key "prototype") (.object target) h.nodes.length with
  | none => rfl
  | some r =>
    rcases r with ⟨⟨_|_|_⟩|_|_,t⟩ <;> try rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,make,Flow.Linear.emit_effect]
    exact body_effect ..

end JsProof.Test262.ClassDefault.DefaultFlow

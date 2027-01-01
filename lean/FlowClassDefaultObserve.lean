import FlowClassDefaultInit

/-! Assertions read their operands left-to-right on the current heap.
    The prototype named by a property is distinguished from the actual
    internal prototype used for membership. -/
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
open ObjectBox (Brand)
open Flow.Linear (isolate isolate_eq)
open ObjectBox.BoxFlow (direct direct_effect contains contains_effect)

def proto (name : String) : Code ObjectId :=
  .read fun h =>
  fetch (objectId h name) fun id =>
  (direct id (key "prototype")).bind fun
    | .object p => .done p
    | _ => .blocked "non-object prototype"

theorem proto_effect (name h) :
    effect (proto name) h = (prototype h name).map fun i => (i,h) := by
  rw [proto,effect,prototype]
  cases objectId h name with
  | none => rfl
  | some id =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,direct_effect]
    cases ObjectBox.own h id (key "prototype") with
    | none => rfl
    | some v => cases v <;> rfl

def parent (name : String) (select : Bool) : Code V :=
  (if select then proto name else .read fun h => fetch (objectId h name) .done).bind fun id =>
    .read fun h => fetch (ClassDefault.prototypeOf h (.object id)) .done

theorem parent_effect (name select h) :
    effect (parent name select) h = (do
      let id ← if select then prototype h name else objectId h name
      ClassDefault.prototypeOf h (.object id)).map fun v => (v,h) := by
  rw [parent,sequence]
  cases select
  · rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true),effect]
    cases objectId h name with
    | none => rfl
    | some id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some,effect]
      cases ClassDefault.prototypeOf h (.object id) <;> rfl
  · rw [ite_eq_left rfl,ite_eq_left rfl,proto_effect]
    cases prototype h name with
    | none => rfl
    | some id =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,effect]
      cases ClassDefault.prototypeOf h (.object id) <;> rfl

def operand (m : Machine) : Term → Code V
  | .value v => .done v
  | .binding x => .read fun h => fetch (ObjectBox.lookup h x) .done
  | .property x k => .read fun h => fetch (objectId h x) fun id => direct id k
  | .constructor x => (proto x).bind fun p => direct p (key "constructor")
  | .typeof name => fetch (m.lookup name) fun cls =>
    insist cls.layout.isSome (.done (str "function"))
  | .prototypeOf x which => parent x which
  | .comparePrototype x name => .read fun h =>
    fetch (objectId h x) fun id =>
    (proto name).bind fun p =>
    .read fun t => fetch (ClassDefault.prototypeOf t (.object id)) fun actual =>
      .done (flag (decide (actual = .object p)))
  | .member x name =>
    fetch (m.lookup name) fun cls => fetch cls.layout fun layout =>
    .read fun h => fetch (objectId h x) fun id =>
    (contains layout.prototype h.nodes.length id).bind fun b => .done (flag b)

theorem operand_effect (t m) :
    effect (operand m t) m.heap = (Term.eval m t).map fun v => (v,m.heap) := by
  cases t with
  | value _ => rfl
  | binding x =>
    rw [operand,effect,Term.eval]
    cases ObjectBox.lookup m.heap x <;> rfl
  | property x k =>
    rw [operand,effect,Term.eval]
    cases objectId m.heap x with
    | none => rfl
    | some id => exact direct_effect id k _
  | constructor x =>
    rw [operand,sequence,proto_effect,Term.eval]
    cases prototype m.heap x with
    | none => rfl
    | some p => exact direct_effect p (key "constructor") _
  | typeof name =>
    rw [operand,Term.eval]
    cases m.lookup name with
    | none => rfl
    | some cls =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases cls.layout.isSome <;> rfl
  | prototypeOf x which => exact parent_effect x which _
  | comparePrototype x name =>
    rw [operand,effect,Term.eval]
    cases objectId m.heap x with
    | none => rfl
    | some id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,proto_effect]
      cases prototype m.heap name with
      | none => rfl
      | some p =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,effect]
        cases ClassDefault.prototypeOf m.heap (.object id) <;> rfl
  | member x name =>
    rw [operand,Term.eval]
    cases m.lookup name with
    | none => rfl
    | some cls =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases cls.layout with
      | none => rfl
      | some layout =>
        dsimp only [Option.bind_some,effect]
        cases objectId m.heap x with
        | none => rfl
        | some id =>
          dsimp only [Option.bind_some]
          rw [sequence,contains_effect]
          cases ObjectBox.chain m.heap layout.prototype m.heap.nodes.length id <;> rfl

def compare (lhs rhs : Term) : Script Unit :=
  .read fun m =>
  (isolate m.heap (operand m lhs)).bind fun left =>
  (isolate m.heap (operand m rhs)).bind fun right =>
  insist (decide (left.1 = right.1)) (.done ())

theorem compare_effect (lhs rhs m) :
    effect (compare lhs rhs) m = (observe m lhs rhs).map fun t => ((),t) := by
  rw [compare,effect,sequence,isolate_eq,operand_effect,observe]
  cases Term.eval m lhs with
  | none => rfl
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [sequence,isolate_eq,operand_effect]
    cases Term.eval m rhs with
    | none => rfl
    | some b =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      cases decide (a = b) <;> rfl

end JsProof.Test262.ClassDefault.DefaultFlow

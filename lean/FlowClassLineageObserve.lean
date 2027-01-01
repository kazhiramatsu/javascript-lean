import FlowClassLineageInput

/-! Differentiate a captured value from a valueOf reader, which
    performs a second read against the original receiver. -/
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

def named (i : ObjectId) : Code V :=
  (load i (key "valueOf")).bind fun
    | .object id => .read fun h =>
      fetch (method h id) fun
        | .captured v => .done v
        | .reader field => load i (key field)
    | _ => .blocked "valueOf is not a function"

theorem named_effect (i h) : Reads h (named i) (namedReader h i) := by
  have first := loaded i (key "valueOf") h
  unfold Reads at first ⊢
  rw [named,sequence,first,namedReader]
  cases read h i (key "valueOf") with
  | none => rfl
  | some v =>
    cases v with
    | object id =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [effect]
      cases method h id with
      | none => rfl
      | some m =>
        cases m with
        | captured => rfl
        | reader field => exact loaded i (key field) h
    | _ => rfl

def viewObject (view : View) (i : ObjectId) : Code V :=
  .read fun h =>
  fetch (h.node i) fun o =>
  match view with
  | .valueOf => named i
  | .namesLength symbols =>
    insist (h.extra.created.contains i) <|
    .done (num (o.ownKeys.filter fun k => isSymbol k == symbols).length)
  | .extensible => .done (flag o.extensible)
  | .ownPrototype =>
    insist (i == isPrototypeId) <|
    .done (flag (o.own (key "prototype")).isSome)
  | .stringTag =>
    insist (i == isPrototypeId && callable h i) (.done (str "[object Function]"))
  | .typeOf => .blocked "typeof does not inspect a node"

def view : View → V → Code V
  | .typeOf,v => .read fun h => .done (typeof h v)
  | q,.object i => viewObject q i
  | _,_ => .blocked "object view requires a receiver"

theorem view_effect (q v h) : Reads h (view q v) (inspect h q v) := by
  cases v with
  | object i =>
    cases q with
    | typeOf => rfl
    | valueOf =>
      dsimp only [Reads,view,viewObject,effect,inspect]
      cases h.node i with
      | none => rfl
      | some => exact named_effect i h
    | namesLength =>
      dsimp only [Reads,view,viewObject,effect,inspect]
      cases h.node i <;> cases h.extra.created.contains i <;> rfl
    | extensible =>
      dsimp only [Reads,view,viewObject,effect,inspect]
      cases h.node i <;> rfl
    | ownPrototype =>
      dsimp only [Reads,view,viewObject,effect,inspect]
      cases h.node i <;> cases (i == isPrototypeId) <;> rfl
    | stringTag =>
      dsimp only [Reads,view,viewObject,effect,inspect]
      cases h.node i <;> cases (i == isPrototypeId && callable h i) <;> rfl
  | _ => cases q <;> rfl

end JsProof.Test262.ObjectLineage.LineageFlow

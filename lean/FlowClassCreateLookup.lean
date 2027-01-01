import FlowClassCreateBody

/-! Resolve the base first. Own-data questions require an ordinary
    prototype, whereas a descriptor snapshot examines only the current
    node. A real lookup can dispatch a user accessor. -/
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
open Flow.Linear.Query (Reads)

def base (b : Base) : Code ObjectId :=
  .read fun h => fetch (resolve h.extra b) fun
    | .object i => .done i
    | _ => .blocked "expected a bound object"

theorem base_effect (b h) :
    effect (base b) h = (address h b).map fun id => (id,h) := by
  rw [base,effect,address]
  cases resolve h.extra b with
  | none => rfl
  | some v => cases v <;> rfl

def get (i : ObjectId) (k : Key) : Code Answer :=
  .read fun h => Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length

theorem get_effect (i k h) :
    effect (get i k) h = Objects.get hooks.call h i k (.object i) h.nodes.length := by
  rw [get,effect,effect_of_implements (Flow.OrdinaryAccess.get_iff dispatch ..)]

def access (b : Base) (k : Key) : Code V :=
  (base b).bind fun i =>
  (get i k).bind fun
    | .normal v => .done v
    | _ => .blocked "access must complete normally"

theorem access_effect (b k h) :
    effect (access b k) h = evaluate h (.lookup b k) := by
  rw [access,sequence,base_effect,evaluate]
  cases address h b with
  | none => rfl
  | some i =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,get_effect]
    cases Objects.get hooks.call h i k (.object i) h.nodes.length with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def own (b : Base) (k : Key) : Code V :=
  (base b).bind fun i =>
  (Flow.PrototypeGraph.contains i Brand.ordinary.prototype).bind fun inherited =>
  insist inherited <|
  .read fun h => fetch (h.node i) fun o => .done (flag (o.own k).isSome)

theorem own_effect (b k h) : effect (own b k) h = evaluate h (.own b k) := by
  rw [own,sequence,base_effect,evaluate]
  cases address h b with
  | none => rfl
  | some i =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,Flow.PrototypeGraph.contains_effect]
    cases Lineage.contains h i Brand.ordinary.prototype with
    | none => rfl
    | some no =>
      cases no with
      | false => rfl
      | true =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,insist]
        rw [ite_eq_left rfl,effect]
        cases h.node i <;> rfl

def snapshot (b : Base) (k : Key) : Code V :=
  (base b).bind fun i =>
  .read fun h =>
  fetch (h.node i) fun o =>
  match o.own k with
  | some d => object (DescriptorScripts.attributes d)
  | none => .done .undef

theorem snapshot_effect (b k h) :
    effect (snapshot b k) h = evaluate h (.snapshot b k) := by
  rw [snapshot,sequence,base_effect,evaluate]
  cases address h b with
  | none => rfl
  | some i =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    cases h.node i with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_some]
      cases o.own k <;> rfl

end JsProof.Test262.ObjectCreate.CreateFlow

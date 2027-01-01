import FlowClassArrayBuild
import FlowClassPrototypeWalk

/-! Visibility and ordinary Get are separate from the identity
    checks on a borrowed method. Prototype queries walk one edge at a time. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayScripts.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def object (b : Base) : Code ObjectId :=
  (base b).bind fun
  | .object i => .read fun t => insist (visible t i) (.done i)
  | _ => .blocked "property base is not an object"

theorem object_effect (b h) : effect (object b) h = readBase h b := by
  rw [object,readBase]
  apply receiving (base_effect b h)
  intro v t
  cases v with
  | object i =>
    rw [effect]
    apply allowed
    intros
    rfl
  | _ => rfl

def inherits (proto i : ObjectId) : Code V :=
  .read fun h =>
    (fetch (h.node i) (fun o => Flow.PrototypeGraph.walk proto o.prototype h.nodes.length)).bind fun yes =>
    .done (.primitive (.flag yes))

theorem inherits_effect (proto i h) :
    effect (inherits proto i) h =
      (do return (.primitive (.flag (← inherited h proto i)),h)) := by
  rw [inherits,effect]
  have same : Reads h (fetch (h.node i) (fun o =>
      Flow.PrototypeGraph.walk proto o.prototype h.nodes.length)) (inherited h proto i) := by
    rw [inherited]
    apply Reads.fetch
    intro o
    exact Flow.Linear.effect_of_implements (Flow.PrototypeGraph.walk_iff proto o.prototype _) h
  exact same.then_do (fun _ => rfl)

def tag (i : ObjectId) : Code V := .read fun h => fetch (tagged h i) fun pair => .done pair.1

theorem tag_effect (i h) : effect (tag i) h = tagged h i := by
  rw [tag,effect,tagged]
  cases isArray h i <;> cases isFunction i <;> rfl

def expression : Expr → Code V
  | .base b => base b
  | .read b k => (object b).bind fun i => fetch k.key (SearchScripts.SearchFlow.value i)
  | .owns b k => (object b).bind fun i => .read fun t => fetch (t.node i) fun o =>
    fetch k.key fun key => .done (.primitive (.flag (o.own key).isSome))
  | .tag b => (object b).bind tag
  | .callTag b k => (object b).bind fun i =>
    fetch k.key fun key => (SearchScripts.SearchFlow.value i key).bind fun
    | .object method => insist (decide (method = objectString)) (tag i)
    | _ => .blocked "missing toString"
  | .typeof b => (base b).bind fun
    | .object id => .done (.primitive (.text
        (Assignments.ascii (if isFunction id then "function" else "object"))))
    | _ => .blocked "typeof expected an object"
  | .proto b => (object b).bind fun i => .read fun t => fetch (t.node i) fun o =>
    .done (match o.prototype with | none => .primitive .null | some p => .object p)
  | .inherits p b => (object b).bind (inherits p.id)
  | .instance b => (object b).bind (inherits arrayProto)

theorem expression_effect (e h) : effect (expression e) h = e.eval h := by
  cases e with
  | base b => exact base_effect b h
  | read b k =>
    rw [expression,Expr.eval]
    apply receiving (object_effect b h)
    intro i t
    apply Reads.visit
    intro key
    exact SearchScripts.SearchFlow.value_effect i key t
  | owns b k =>
    rw [expression,Expr.eval]
    apply receiving (object_effect b h)
    intro i t
    rw [effect]
    apply Reads.visit
    intro o
    apply Reads.visit
    intros
    rfl
  | tag b =>
    rw [expression,Expr.eval]
    exact receiving (object_effect b h) tag_effect
  | callTag b k =>
    rw [expression,Expr.eval]
    apply receiving (object_effect b h)
    intro i t
    apply Reads.visit
    intro key
    apply receiving (SearchScripts.SearchFlow.value_effect i key t)
    intro status u
    cases status with
    | object method =>
      by_cases ok : method = objectString
      · dsimp only
        unfold guard
        rw [ite_eq_left ok,decide_eq_true ok]
        exact tag_effect i u
      · dsimp only
        unfold guard
        rw [ite_eq_right ok,decide_eq_false ok]
        rfl
    | _ => rfl
  | typeof b =>
    rw [expression,Expr.eval]
    apply receiving (base_effect b h)
    intro v t
    cases v <;> rfl
  | proto b =>
    rw [expression,Expr.eval]
    apply receiving (object_effect b h)
    intro i t
    rw [effect]
    apply Reads.visit
    intros
    rfl
  | inherits p b =>
    rw [expression,Expr.eval]
    exact receiving (object_effect b h) (inherits_effect p.id)
  | «instance» b =>
    rw [expression,Expr.eval]
    exact receiving (object_effect b h) (inherits_effect arrayProto)

end JsProof.Test262.ArrayScripts.ArrayFlow

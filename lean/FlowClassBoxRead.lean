import FlowClassOrdinaryLookup
import FlowClassLinearFallback
import FlowClassLinearScope
import Test262ObjectBoxValues

/-! Data-only reads distinguish missing properties, which return
    undefined, from accessors outside this realm. A prototype membership
    query advances one link per VM read, without invoking user code. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
abbrev Code := Flow.Linear.Code World

def load (id : ObjectId) (k : Key) : Code V :=
  .read fun h =>
  (Flow.OrdinaryAccess.lookup id k h.nodes.length).bind fun
    | none => .done .undef
    | some ⟨_,.data v ..⟩ => .done v
    | _ => .blocked "accessor in data-only read"

theorem load_effect (id k h) :
    effect (load id k) h = (read h id k).map fun v => (v,h) := by
  rw [load,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..),read]
  cases search h id k h.nodes.length with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some found =>
      rcases found with ⟨owner,d⟩
      cases d <;> rfl

def direct (id : ObjectId) (k : Key) : Code V :=
  .read fun h => fetch (h.node id) fun o =>
    match o.own k with
    | some (.data v ..) => .done v
    | _ => .blocked "missing own data property"

theorem direct_effect (id k h) :
    effect (direct id k) h = (own h id k).map fun v => (v,h) := by
  rw [direct,effect,own]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases o.own k with
    | none => rfl
    | some d => cases d <;> rfl

def contains (want : ObjectId) : Nat → ObjectId → Code Bool
  | 0,_ => .blocked "prototype search exhausted"
  | fuel+1,i => .read fun h => fetch (h.node i) fun o =>
    match o.prototype with
    | none => .done false
    | some p => if p == want then .done true else contains want fuel p

theorem contains_effect (want n i h) :
    effect (contains want n i) h = (chain h want n i).map fun b => (b,h) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [contains,effect,chain]
    cases h.node i with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases o.prototype with
      | none => rfl
      | some parent =>
        dsimp only
        cases parent == want with
        | true => rfl
        | false => exact ih parent

end JsProof.Test262.ObjectBox.BoxFlow

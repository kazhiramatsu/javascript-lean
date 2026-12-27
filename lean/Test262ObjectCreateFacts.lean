import Test262ObjectCreate
import ObjectCreateKeys

/-!
Normal completion exposes exactly the object allocated for this call.
A failed call preserves the explicit callback state, performs no store to
the destination and stops while collecting descriptor entries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)

variable {h t : World} {spec : Create} {dest : Option String}

theorem stored_nodes {a : Input} {out : Response}
    (ok : storeResult a dest out = some t) :
    out.1 = .normal (.object a.heap.nodes.length) →
    t.nodes = out.2.nodes ∧ t.extra.created = a.heap.nodes.length :: out.2.extra.created := by
  obtain ⟨r,s⟩ := out
  intro normal
  cases normal
  cases dest with
  | none => cases ok; exact ⟨rfl,rfl⟩
  | some x =>
    rw [storeResult] at ok
    obtain ⟨_,changed,finish⟩ := unpack ok
    obtain ⟨_,_,put⟩ := unpack changed
    cases put
    cases finish
    exact ⟨rfl,rfl⟩

theorem Step.created (ok : Step h (.create dest spec) t) :
    ∃ a u, arguments h spec = some a ∧
      Creation.Creates hooks a.heap a.prototype a.source (.normal (.object a.heap.nodes.length),u) ∧
      t.nodes = u.nodes ∧ t.extra.created = a.heap.nodes.length :: u.extra.created ∧
      ∃ after ds, t.node a.heap.nodes.length = some after ∧
        Creation.AppliedAll (Creation.blank a.prototype) after ds := by
  obtain ⟨a,⟨r,s⟩,input,ran,stored⟩ := ok.1
  have shape := (ran.result stable).2
  cases r with
  | typeError | throwValue => cases stored
  | normal v =>
    change v = .object a.heap.nodes.length ∧ _ at shape
    obtain ⟨rfl,after,ds,found,installed⟩ := shape
    obtain ⟨nodes,remember⟩ := stored_nodes stored rfl
    refine ⟨a,s,input,ran,nodes,remember,after,ds,?_,installed⟩
    change t.nodes = s.nodes at nodes
    unfold Heap.node
    rw [nodes]
    exact found

def Expected (rangeExpected : Bool) (r : Objects.Completion V) (s : World) : Prop :=
  if rangeExpected then ∃ id o, r = .throwValue (.object id) ∧ s.node id = some o ∧
    o.prototype = some (extraPrototype 4)
  else r = .typeError

theorem expected_iff {b : Bool} {r : Objects.Completion V} :
    expectedError b (r,t) = true ↔ Expected b r t := by
  cases b with
  | false =>
    cases r with
    | throwValue v => cases v <;> constructor <;> intro e <;> cases e
    | _ => constructor <;> intro e <;> cases e <;> rfl
  | true =>
    constructor
    · intro ok
      cases r with
      | throwValue v =>
        cases v with
        | object id =>
          cases source : t.node id with
          | none => rw [expectedError,source] at ok; cases ok
          | some o =>
            rw [expectedError,source] at ok
            refine ⟨id,o,rfl,source,?_⟩
            change (o.prototype == some (extraPrototype 4)) = true at ok
            cases parent : o.prototype with
            | none => rw [parent] at ok; cases ok
            | some p =>
              rw [parent] at ok
              change (p == extraPrototype 4) = true at ok
              exact congrArg some (Nat.eq_of_beq_eq_true ok)
        | _ => cases ok
      | _ => cases ok
    · rintro ⟨id,o,rfl,node,proto⟩
      rw [expectedError,node]
      change (o.prototype == some (extraPrototype 4)) = true
      rw [proto]; rfl

theorem Step.failed {expected : Bool} (ok : Step h (.throws expected dest spec) t) :
    ∃ a r u src props,
      arguments h spec = some a ∧ Expected expected r u ∧
      Creation.Creates hooks a.heap a.prototype a.source (r,u) ∧
      a.source = some src ∧ a.heap.node src = some props ∧
      Objects.Properties.Collects hooks (Creation.start a.heap a.prototype).nodes.length src
        (Creation.start a.heap a.prototype) props.ownKeys (r.map (fun _ => []),u) ∧
      t.nodes = u.nodes ∧ t.extra.locals = u.extra.locals ∧
      Lineage.Kept a.heap t ∧ t.node a.heap.nodes.length = some (Creation.blank a.prototype) := by
  obtain ⟨_,a,⟨r,u⟩,input,ran,expectedError,rfl⟩ := ok.1
  have bad : ∀ v, r ≠ .normal v := by
    intro v eq
    subst r
    cases expectedError
  obtain ⟨kept,empty,src,props,source,node,scan⟩ := ran.before_writes stable bad
  exact ⟨a,r,u,src,props,input,expected_iff.mp expectedError,ran,source,node,scan,rfl,rfl,
    fun _ _ hit => kept _ _ hit,empty⟩

theorem Step.definition {b : Base} {k : Key} {expr : Expr}
    (ok : Step h (.define b k expr) t) :
    ∃ i v s d u before after, address h b = some i ∧ Evaluates h expr v s ∧
      Objects.Properties.toDescriptor hooks s s.nodes.length v = some (.normal d,u) ∧
      d.valid = true ∧ u.node i = some before ∧ Objects.Properties.Applied before k d after ∧
      t.node i = some after ∧ t = u.setNode i after := by
  obtain ⟨id,v,s,addr,e,defined⟩ := ok.1
  obtain ⟨d,u,before,after,converted,valid,found,applied,installed,written⟩ :=
    Objects.Properties.successful_definition defined
  exact ⟨id,v,s,d,u,before,after,addr,e,converted,valid,found,applied,installed,written⟩
end JsProof.Test262.ObjectCreate

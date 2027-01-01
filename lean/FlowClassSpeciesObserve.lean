import FlowClassSpeciesSetup

/-! Prototype, length and brand checks run on the heap left by the
    preceding call. Resolution never substitutes a proxy for its target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def observe : Observation → Code Bool
  | .same id expected => .read fun h => fetch (lookup h id) fun v => .done (compare v expected)
  | .length id expected => .read fun h =>
    fetch (objectNamed h id) fun i => (resolve i).bind fun
      | some base => fetch (h.node base) fun o =>
        match o.own Assign.lengthKey with
        | some (.data v ..) => .done (compare v expected)
        | _ => .blocked "expected length"
      | none => .blocked "revoked"
  | .proto name r => .read fun h =>
    fetch (objectNamed h name) fun i => (resolve i).bind fun
      | some base => fetch (h.node base) fun o =>
        fetch (r.resolve h) fun fn => (resolve fn).bind fun
          | some ctor => fetch (h.node ctor) fun ref =>
            match ref.own prototypeKey with
            | some (.data (.object expected) ..) => .done (o.prototype == some expected)
            | _ => .blocked "expected prototype"
          | none => .blocked "revoked constructor"
      | none => .blocked "revoked"
  | .array id => .read fun h => fetch (objectNamed h id) fun i =>
      (brand i).bind fun
      | .normal yes => .write h (.done yes)
      | _ => .blocked "revoked"
  | .builtin _ => .done true

theorem observe_effect (obs h) : Reads h (observe obs) (Observation.check h obs) := by
  cases obs with
  | builtin => rfl
  | same id expected =>
    rw [observe,Observation.check]
    exact Reads.fetch fun _ => rfl
  | length id expected =>
    rw [observe,Observation.check]
    apply Reads.fetch
    intro i
    apply (resolved i h).bind
    intro r
    cases r with
    | none => rfl
    | some =>
      apply Reads.fetch
      intro o
      cases o.own Assign.lengthKey with
      | none => rfl
      | some d => cases d <;> rfl
  | proto name ref =>
    rw [observe,Observation.check]
    apply Reads.fetch
    intro i
    apply (resolved i h).bind
    intro r
    cases r with
    | none => rfl
    | some =>
      apply Reads.fetch
      intro o
      apply Reads.fetch
      intro fn
      apply (resolved fn h).bind
      intro c
      cases c with
      | none => rfl
      | some =>
        apply Reads.fetch
        intro ctor
        cases ctor.own prototypeKey with
        | none => rfl
        | some d =>
          cases d with
          | accessor => rfl
          | data v => cases v <;> rfl
  | array id =>
    rw [observe,Observation.check]
    apply Reads.fetch
    intro i
    unfold Reads
    rw [sequence,brand_effect]
    cases isArray h i with
    | none => rfl
    | some p =>
      obtain ⟨c,t⟩ := p
      cases c <;> rfl

end JsProof.Test262.SpeciesScripts.SpeciesFlow

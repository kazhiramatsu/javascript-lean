import FlowClassStringCreationInvoke
import FlowClassLineage

/-! The constructor observer reads the object before the global binding. The prototype observer starts at the first parent. Loose comparison invokes exotic conversion, strict comparison skips it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCreation.CreationFlow
open Objects
open Flow.Linear (effect sequence machine fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allow given found)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open PrimitiveHome (key)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires primitive primitive_effect
  allocate object get get_effect)
open StringCalls.ArgumentFlow (methods models input input_effect)
open Objects.Strings.Creation (Input)
open Values (Text Datum)

open Flow.PrototypeGraph (contains contains_effect)

def kind : V → Code Text
  | .object i => .read fun h => fetch (StringScripts.unbox h 14 i) fun
    | .primitive (.text _) => .done (Assignments.ascii "object")
    | _ => .blocked "missing String payload"
  | .primitive (.text _) => .done (Assignments.ascii "string")
  | _ => .blocked "expected a string"

theorem kind_reads (v h) : Reads h (kind v) (typeName h v) := by
  cases v with
  | object i =>
    rw [Reads,kind,effect,typeName]
    rcases StringScripts.unbox h 14 i with _|(_|_|_) <;> try rfl
    rename_i d
    cases d <;> rfl
  | primitive d => cases d <;> rfl
  | _ => rfl

def verify (v : V) : Test → Code Unit
  | .typeOf s => (kind v).bind fun name => insist (decide (name = s)) (.done ())
  | .constructorIsString =>
    match v with
    | .object i => (get i (key "constructor")).bind fun
      | .normal fn => (get 36 (key "String")).bind fun
        | .normal target => insist (decide (fn = target ∧ target = .object 35)) (.done ())
        | _ => .blocked "missing global String"
      | _ => .blocked "missing constructor"
    | _ => .blocked "expected a String object"
  | .prototypeInChain =>
    match v with
    | .object i => (get 36 (key "String")).bind fun
      | .normal (.object fn) => (get fn (key "prototype")).bind fun
        | .normal (.object j) => (contains i j).bind fun b => insist b (.done ())
        | _ => .blocked "missing prototype"
      | _ => .blocked "missing global String"
    | _ => .blocked "expected a String object"
  | .compareText true yes s => insist (decide (strictText s v = yes)) (.done ())
  | .compareText false yes s =>
    (Flow.Coercion.run methods realm.ops.toPrimitive none v).bind fun
    | .normal raw => insist (decide (strictText s raw = yes)) (.done ())
    | _ => .blocked "conversion failed"
  | .same s =>
    match v with
    | .primitive d => insist (Harness.same d (.text s)) (.done ())
    | _ => .blocked "not primitive"

theorem verify_effect (v x h) : effect (verify v x) h = (observe h v x).map receipt := by
  cases x with
  | typeOf s =>
    rw [verify,observe]
    rw [sequence,kind_reads v h]
    cases typeName h v with
    | none => rfl
    | some name =>
      dsimp only [Option.bind_eq_bind,Option.map_some,Option.bind_some]
      apply given
      intro _
      rfl
  | constructorIsString =>
    cases v with
    | object i =>
      rw [verify,observe]
      apply Flow.Linear.Gate.value (get_effect i (key "constructor") h)
      intro result t
      cases result with
      | normal fn =>
        apply Flow.Linear.Gate.value (get_effect 36 (key "String") t)
        intro next u
        cases next with
        | normal target => apply given;intro _;rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | prototypeInChain =>
    cases v with
    | object i =>
      rw [verify,observe]
      apply Flow.Linear.Gate.value (get_effect 36 (key "String") h)
      intro result t
      rcases result with (_|_|_) <;> try rfl
      rename_i v
      rcases v with (_|fn|_) <;> try rfl
      apply Flow.Linear.Gate.value (get_effect fn (key "prototype") t)
      intro next u
      rcases next with (_|_|_) <;> try rfl
      rename_i p
      rcases p with (_|j|_) <;> try rfl
      dsimp only
      rw [sequence,contains_effect]
      cases Lineage.contains u i j with
      | none => rfl
      | some b => cases b <;> rfl
    | _ => rfl
  | compareText strict yes s =>
    cases strict with
    | true => rw [verify,observe]; apply given;intro _;rfl
    | false =>
      rw [verify,observe]
      apply Flow.Linear.Gate.value
        (effect_of_implements (Flow.Coercion.run_iff models realm.ops.toPrimitive none v) h)
      intro result t
      cases result with
      | normal => apply given;intro _;rfl
      | _ => rfl
  | same s =>
    cases v with
    | primitive d => rw [verify,observe];apply allow;intro _;rfl
    | _ => rfl

end JsProof.Test262.StringCreation.CreationFlow

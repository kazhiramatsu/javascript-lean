import FlowClassStringMutationText

/-! Resolve each ancestor at observation time. A string call reads
    its expected value only after the method returns normally. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMutation.MutationFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allowed allow given found)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open RegExpMatch.AccessFlow (load load_effect)
open StringCreation.CreationFlow (verify verify_effect)
open PrimitiveHome (key)
open StringCalls (remember)

def inherited (i j : ObjectId) : Code Unit :=
  (Flow.PrototypeGraph.contains i j).bind expectTrue

theorem inherited_effect (i j h) : effect (inherited i j) h =
    (do guard (← Lineage.contains h i j); pure h).map receipt := by
  rw [inherited,sequence,Flow.PrototypeGraph.contains_effect]
  cases Lineage.contains h i j with
  | none => rfl
  | some b => cases b <;> rfl

def inspect (v : V) : Query → Code Unit
  | .constructorIsString => verify v .constructorIsString
  | .compareText strict same s => verify v (.compareText strict same s)
  | .parent a =>
    match v with
    | .object i => (resolve a).bind fun
      | .object j => inherited i j
      | _ => .blocked "missing ancestor"
    | _ => .blocked "missing child"
  | .property k d =>
    match v with
    | .object i => (load i k).bind fun
      | .primitive a => expectTrue (Harness.strict a d)
      | _ => .blocked "not a primitive"
    | _ => .blocked "missing holder"
  | .stringCall strict same rhs =>
    match v with
    | .object i => (stringify i).bind fun
      | .normal raw => (expected rhs).bind fun s => verify raw (.compareText strict same s)
      | _ => .blocked "unexpected conversion error"
    | _ => .blocked "missing receiver"

theorem inspect_effect (v q h) : effect (inspect v q) h = (holds h v q).map receipt := by
  cases q with
  | constructorIsString | compareText => rw [inspect,holds,verify_effect]
  | parent a =>
    rcases v with _|i|_ <;> try rfl
    rw [inspect,holds]
    apply Flow.Linear.Gate.value (resolve_effect a h)
    rintro (_|j|_) t <;> try rfl
    exact inherited_effect i j t
  | property k d =>
    rcases v with _|i|_ <;> try rfl
    rw [inspect,holds]
    apply Flow.Linear.Gate.value (load_effect i k h)
    rintro (a|_|_) t <;> try rfl
    dsimp only
    cases Harness.strict a d <;> rfl
  | stringCall strict same rhs =>
    rcases v with _|i|_ <;> try rfl
    rw [inspect,holds]
    apply Flow.Linear.Gate.value (stringify_effect i h)
    rintro (raw|_|_) t <;> try rfl
    dsimp only
    rw [sequence,expected_reads]
    cases rhs.eval t with
    | none => rfl
    | some s => exact verify_effect ..

end JsProof.Test262.StringMutation.MutationFlow

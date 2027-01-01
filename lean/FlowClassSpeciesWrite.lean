import FlowClassSpeciesInput
import FlowClassOrdinarySet

/-! Assignment uses ordinary Set with the original receiver. The
    constructor or species key is checked after evaluating the initializer. -/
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

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun fn self args => Flow.Linear.onBlocked (invoke fn self args) (.done .typeError)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire calls := by
  intro id self args h out t
  rw [Flow.Linear.runs_iff,fire,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,
    invoke_effect]
  dsimp only [calls]
  cases SpeciesScripts.invoke h id self args <;> rfl

def assign (i : ObjectId) (k : Key) (x : V) : Code Unit :=
  .read fun h => (Flow.OrdinaryAccess.set fire i k x (.object i) h.nodes.length).bind fun
  | .normal true => .done ()
  | _ => .blocked "failed assignment"

theorem assigned (i k x h) :
    effect (assign i k x) h = (do
      let (.normal true,t) ← Objects.set calls h i k x (.object i) h.nodes.length | none
      return t).map receipt := by
  rw [assign,effect]
  apply Flow.Linear.Gate.value (Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.set_iff dispatches i k x (.object i) h.nodes.length) h)
  intro result _
  cases result with
  | normal flag => cases flag <;> rfl
  | _ => rfl

def own (i : ObjectId) (k : Key) (x : V) : Code Unit :=
  .read fun h => fetch (search h i k h.nodes.length) fun
  | none | some ⟨_,.data ..⟩ => assign i k x
  | _ => .blocked "accessor assignment"

theorem own_effect (i k x h) : effect (own i k x) h = (SpeciesScripts.own h i k x).map receipt := by
  rw [own,effect,SpeciesScripts.own]
  apply found
  intro hit
  cases hit with
  | none => exact assigned i k x h
  | some found =>
    obtain ⟨owner,d⟩ := found
    cases d with
    | data => exact assigned i k x h
    | accessor => rfl

def write (r : Reference) (key : Key) (init : Initializer) : Code Unit :=
  .read fun h => fetch (r.resolve h) fun i =>
    (input init).bind fun x => (resolve i).bind fun
      | none => .blocked "revoked"
      | some base => insist (base == i && (key == ArraySpecies.ctorKey || key == ArraySpecies.speciesKey))
          (own i key x)

theorem write_effect (r key init h) :
    effect (write r key init) h = (SpeciesScripts.write h r key init).map receipt := by
  rw [write,effect,SpeciesScripts.write]
  apply found
  intro i
  apply Flow.Linear.Gate.value (input_effect init h)
  intro x t
  apply Flow.Linear.Gate.after (resolved i t)
  intro base
  cases base with
  | none => rfl
  | some j =>
    apply allow
    intro _
    exact own_effect i key x t

end JsProof.Test262.SpeciesScripts.SpeciesFlow

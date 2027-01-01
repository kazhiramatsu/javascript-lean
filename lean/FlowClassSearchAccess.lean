import FlowClassSearchRun
import FlowClassSearchBind
import FlowClassLinearFallback
import FlowClassLinearScope
import FlowClassOrdinarySet
import FlowLinearIsolate
import Test262ArraySearchExec

/-! Resolve array and inherited properties on the current heap. A missing
    method body in the data-only realm is represented by noCalls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchScripts.SearchFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Flow.OrdinaryAccess (lookup lookup_iff)

abbrev Code := Flow.Linear.Code Realm

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun _ _ _ => .done .typeError

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire ArrayScripts.noCalls :=
  fun _ _ _ => Flow.Effect.Implements.done (Objects.Completion.typeError (A := V))

def load (i : ObjectId) (key : Key) : Code (Objects.Completion V) :=
  .read fun h => Flow.OrdinaryAccess.get fire i key (.object i) h.nodes.length

theorem load_effect (i key h) :
    effect (load i key) h = Objects.get ArrayScripts.noCalls h i key (.object i) h.nodes.length := by
  rw [load,effect]
  exact Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.get_iff dispatches i key (.object i) h.nodes.length) h

def value (i : ObjectId) (k : Key) : Code V :=
  (load i k).bind fun
  | .normal v => .done v
  | _ => .blocked "array read failed"

theorem value_effect (i k h) :
    effect (value i k) h = ArrayScripts.read h i k := by
  rw [value,sequence,load_effect,ArrayScripts.read]
  cases Objects.get ArrayScripts.noCalls h i k (.object i) h.nodes.length with
  | none => rfl
  | some p => rcases p with ⟨_|_|_,_⟩ <;> rfl

def has {S : Type} (i : ObjectId) (k : Key) : Flow.Linear.Code (Heap S) (Objects.Completion Bool) :=
  .read fun h => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit => .done (.normal hit.isSome)

theorem has_effect {S : Type} (i k) (h : Heap S) :
    effect (has i k) h = (search h i k h.nodes.length).map
      (fun hit => (Objects.Completion.normal hit.isSome,h)) := by
  rw [has,effect,sequence,Flow.Linear.effect_of_implements (lookup_iff ..)]
  cases search h i k h.nodes.length <;> rfl

def wrapped (v : V) : Code (Objects.Completion ObjectId) :=
  .action (fun h => box h v) "unsupported primitive box"

theorem wrapped_effect (v h) : effect (wrapped v) h = box h v :=
  Flow.Linear.action ..

end JsProof.Test262.SearchScripts.SearchFlow

import FlowClassEditRun
import FlowClassSearchEffectsCall
import Test262EditRealm

/-! Array writes retain the updated node even on failed truncation.
    The optional setter fallback belongs only to the total ordinary
    dispatcher used inside the restricted data-write operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EditScripts.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

abbrev Code := Flow.Linear.Code Realm
abbrev ResultCode (A : Type) := Code (Objects.Completion A)

def commit (i : ObjectId) (change : Bool × Object) : ResultCode Unit :=
  .read fun h =>
  .write (h.setNode i change.2) <|
    if change.1 then .done (.normal ()) else .done .typeError

theorem commit_effect (i change h) :
    effect (commit i change) h = some (update h i change) := by
  rw [commit,effect,effect,update]
  cases change.1 <;> rfl

def array (i : ObjectId) (k : Key) (v : V) : ResultCode Unit :=
  .read fun h =>
  fetch (h.node i) fun o =>
  fetch (Arrays.lengthOf o) fun (old,w) =>
  if k = Assign.lengthKey then
    if !w then .done .typeError
    else fetch (ArrayScripts.toNumber (project h) v) fun n =>
      match Arrays.asLength n with
      | none => HookFlow.raise .rangeError
      | some size => commit i (Arrays.resize o old size)
  else commit i (Arrays.writeElement o old w k v)

theorem array_effect (i k v h) : effect (array i k v) h = arrayPut h i k v := by
  rw [array,effect,arrayPut]
  apply Reads.visit
  intro o
  apply Reads.visit
  rintro ⟨old,w⟩
  dsimp only
  by_cases length : k = Assign.lengthKey
  · rw [ite_eq_left length,ite_eq_left length]
    cases w with
    | false => rfl
    | true =>
      apply Reads.visit
      intro n
      cases Arrays.asLength n with
      | none => rfl
      | some => exact commit_effect ..
  rw [ite_eq_right length,ite_eq_right length]
  exact commit_effect ..

theorem partial_resize {i h o old v n size after}
    (node : Heap.node (S := State) h i = some o)
    (writable : Arrays.lengthOf o = some (old,true))
    (num : ArrayScripts.toNumber (project h) v = some n)
    (valid : Arrays.asLength n = some size)
    (refused : Arrays.resize o old size = (false,after)) :
    Runs machine (array i Assign.lengthKey v) h .typeError (h.setNode i after) := by
  rw [Flow.Linear.runs_iff,array_effect,arrayPut,node]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [writable]
  dsimp only [Option.bind_some]
  rw [ite_eq_left rfl]
  rw [ite_eq_right (show ¬(!true) = true by decide)]
  rw [num]
  dsimp only [Option.bind_some]
  rw [valid]
  dsimp only
  rw [refused]
  rfl

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun fn self _ => Flow.Linear.onBlocked (HookFlow.fire fn self) (.done .typeError)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire total := by
  intro id self _ h out t
  rw [Flow.Linear.runs_iff,fire,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,
    HookFlow.fire_effect]
  dsimp only [total]
  cases user h id self <;> rfl

def ordinaryStore (i : ObjectId) (k : Key) (v : V) : ResultCode Unit :=
  .read fun h => (Flow.OrdinaryAccess.set fire i k v (.object i) h.nodes.length).bind fun
    | .normal yes => .done (if yes then .normal () else .typeError)
    | _ => .blocked "unsupported setter effect"

theorem ordinary_effect (i k v h) : effect (ordinaryStore i k v) h = ordinaryPut h i k v := by
  rw [ordinaryStore,effect,ordinaryPut]
  apply receiving (Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.set_iff dispatches i k v (.object i) h.nodes.length) h)
  intro result _
  cases result <;> rfl

end JsProof.Test262.EditScripts.EditFlow

import FlowClassConcatRun
import FlowClassRangeWrite
import Test262ConcatSplit

/-! The Array constructor creates a plain array. An explicit species may
    allocate a fresh receiver and throw, retaining the allocation and call trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ConcatScripts.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect load load_effect)
open SearchEffects (bindName matchesError project)

abbrev Code := Flow.Linear.Code Realm
abbrev OutcomeCode (α : Type) := Code (Objects.Completion α)

def attempt (i : ObjectId) : OutcomeCode ObjectId := .read fun h =>
  fetch (SearchEffects.findBody h i) fun
  | .simple ⟨[],.fail fault⟩ => fetch (h.node i) fun f => fetch (f.own prototypeKey) fun
    | .data (.object p) .. =>
      (emit fun s => s.allocate {prototype := some p}).bind fun receiver =>
      .read fun t => .write (SearchEffects.note t i (.object receiver))
        (emit fun u => SearchEffects.raised u fault)
    | _ => .blocked "constructor prototype"
  | _ => .blocked "constructor body"

theorem attempt_effect (i h) : effect (attempt i) h = failConstruct h i := by
  rw [attempt,effect,failConstruct]
  apply Reads.visit
  intro f
  cases f with
  | simple fn =>
    rcases fn with ⟨actions,ending⟩
    cases actions <;> try rfl
    cases ending <;> try rfl
    apply Reads.visit
    intro o
    apply Reads.visit
    intro d
    rcases d with ⟨(_|_|_),_⟩|_ <;> rfl
  | _ => rfl

def constructPlan (n : Nat) : V → OutcomeCode ObjectId
  | .primitive .undef | .primitive .null => EditScripts.EditFlow.allocate 0 n
  | .object i =>
    if i = ArrayScripts.arrayCtor then EditScripts.EditFlow.allocate 0 n
    else .read fun h =>
      if SearchEffects.ordinary h i || SearchEffects.pureObject h i then .done .typeError
      else attempt i
  | _ => .done .typeError

theorem construct_effect (n v h) : effect (constructPlan n v) h = construct h n v := by
  have created := EditScripts.EditFlow.allocate_effect 0 n h
  cases v with
  | object i =>
    rw [constructPlan,construct]
    by_cases native : i = ArrayScripts.arrayCtor
    · rw [ite_eq_left native,ite_eq_left native]
      exact created
    rw [ite_eq_right native,ite_eq_right native,effect]
    cases SearchEffects.ordinary h i || SearchEffects.pureObject h i
    · exact attempt_effect i h
    · rfl
  | primitive d =>
    cases d with
    | undef | null => exact created
    | _ => rfl
  | _ => rfl

def via (n : Nat) : V → OutcomeCode ObjectId
  | .primitive .undef => EditScripts.EditFlow.allocate 0 n
  | .object i =>
    if i = ArrayScripts.arrayCtor then EditScripts.EditFlow.allocate 0 n
    else next (load i speciesKey) (constructPlan n)
  | _ => .done .typeError

theorem via_effect (n v h) : effect (via n v) h = through h n v := by
  have created := EditScripts.EditFlow.allocate_effect 0 n h
  cases v with
  | object i =>
    rw [via,through]
    by_cases native : i = ArrayScripts.arrayCtor
    · rw [ite_eq_left native,ite_eq_left native]
      exact created
    rw [ite_eq_right native,ite_eq_right native,next]
    apply receiving (load_effect i speciesKey h)
    intro status t
    cases status with
    | normal x => exact construct_effect n x t
    | _ => rfl
  | primitive d =>
    cases d with
    | undef => exact created
    | _ => rfl
  | _ => rfl

def create (i n : Nat) : OutcomeCode ObjectId :=
  .read fun h => if branded h i then next (load i ctorKey) (via n)
    else EditScripts.EditFlow.allocate 0 n

theorem create_effect (i n h) : effect (create i n) h = allocate h i n := by
  rw [create,effect,allocate]
  cases branded h i
  · exact EditScripts.EditFlow.allocate_effect 0 n h
  dsimp only [ite_true,next]
  apply receiving (load_effect i ctorKey h)
  intro status t
  cases status with
  | normal v => exact via_effect n v t
  | _ => rfl

end JsProof.Test262.ConcatScripts.ConcatFlow

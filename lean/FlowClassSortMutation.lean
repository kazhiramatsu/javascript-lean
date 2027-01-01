import FlowClassSortCommit
import FlowClassRangeCompare
import Test262SortSplit

/-! Array mutations inside getters and setters use the same property
    programs as direct calls. Push and pop also check the original method slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

abbrev Code := Flow.Linear.Code Realm
abbrev ResultCode := Flow.ObjectEffect.Code State Empty Empty

def updateEnds (i : ObjectId) (m : ArrayEnds.Method) (args : List V) : Code Unit :=
  let method := ArrayUpdate.Method.ends m
  (RangeScripts.RangeFlow.value i (EditScripts.key method)).bind fun
  | .object fn => insist (decide (fn = EditScripts.slot method)) <|
      (Flow.EditSchedule.invoke EditScripts.EditFlow.methods ⟨method,.object i,args⟩ 8).bind fun
      | .normal _ => .done ()
      | _ => .blocked "end mutation threw"
  | _ => .blocked "missing mutation method"

theorem updated (i m args h) :
    effect (updateEnds i m args) h = (SortScripts.updateEnds h i m args).map receipt := by
  dsimp only [updateEnds,SortScripts.updateEnds]
  apply Flow.Linear.Gate.value (RangeScripts.RangeFlow.value_effect _ _ _)
  intro value t
  cases value with
  | object fn =>
    apply given
    intro _
    apply Flow.Linear.Gate.value (Flow.Linear.effect_of_implements
      (Flow.EditSchedule.invoke_iff EditScripts.EditFlow.models
        ⟨.ends m,.object i,args⟩ 8) t)
    intro result _
    cases result <;> rfl
  | _ => rfl

def putData (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  (writeAt i k v).bind fun
  | .normal () => .done ()
  | _ => .blocked "mutation failed"

theorem wrote (i k v h) : effect (putData i k v) h = (SortScripts.putData h i k v).map receipt := by
  rw [putData,SortScripts.putData]
  apply Flow.Linear.Gate.value (write_effect i k v h)
  intro out t
  cases out <;> rfl

def mutation : Mutation → Code Unit
  | .put id k x => .read fun h => fetch (array h id) fun i => (term x).bind (putData i k)
  | .remove id k => .read fun h => fetch (array h id) fun i => SearchEffects.HookFlow.erase i k
  | .resize id shrink n => .read fun h =>
    fetch (array h id) fun i => fetch (h.node i) fun o => fetch (Arrays.lengthOf o) fun p =>
      insist (!shrink || n ≤ p.1) <|
        let size := if shrink then p.1-n else p.1+n
        insist (decide (size ≤ Arrays.maxLength)) (putData i Assign.lengthKey (ArrayCallback.indexValue size))
  | .push id x => .read fun h => fetch (array h id) fun i =>
      (term x).bind fun v => updateEnds i .push [v]
  | .pop id => .read fun h => fetch (array h id) fun i => updateEnds i .pop []

theorem mutated (op h) : effect (mutation op) h = (Mutation.apply h op).map receipt := by
  cases op with
  | put id k x =>
    rw [mutation,effect,Mutation.apply]
    apply found
    intro i
    apply Flow.Linear.Gate.value (term_effect x h)
    exact fun v t => wrote i k v t
  | remove id k =>
    rw [mutation,effect,Mutation.apply]
    exact found fun i => SearchEffects.HookFlow.erase_effect i k h
  | resize id shrink n =>
    rw [mutation,effect,Mutation.apply]
    apply found
    intro i
    apply found
    intro o
    apply found
    rintro ⟨len,w⟩
    apply allow
    intro _
    apply given
    intro _
    exact wrote _ _ _ _
  | push id x =>
    rw [mutation,effect,Mutation.apply]
    apply found
    intro i
    apply Flow.Linear.Gate.value (term_effect x h)
    exact fun v t => updated i .push [v] t
  | pop id =>
    rw [mutation,effect,Mutation.apply]
    exact found fun i => updated i .pop [] h

end JsProof.Test262.SortScripts.SortFlow

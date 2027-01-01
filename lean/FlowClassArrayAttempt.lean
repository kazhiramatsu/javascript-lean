import FlowClassArrayExpression

/-! Only successful argument evaluation followed by rejected array
    construction, or an invalid writable length, reaches RangeError here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayScripts.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def rejected : Attempt → Code Unit
  | .construct (.invoke _ xs) =>
    (construct xs).bind fun o => insist o.isNone (.done ())
  | .construct _ => .blocked "operation is not an Array call"
  | .length b a =>
    (object b).bind fun i => .read fun t =>
      insist (isArray t i) <|
      (atom a).bind fun v => .read fun ready => fetch (ready.node i) fun o =>
      (SearchScripts.SearchFlow.resize o v).bind fun
      | .range => .done ()
      | .updated _ => .blocked "length update would succeed"

theorem rejected_effect (op h) : effect (rejected op) h = (op.range h).map receipt := by
  cases op with
  | construct b =>
    cases b with
    | invoke ctor xs =>
      rw [rejected,Attempt.range,construct,sequence,sequence,args_effect]
      cases arguments h xs with
      | none => rfl
      | some pair =>
        obtain ⟨vs,t⟩ := pair
        dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
        cases Arrays.construct (some arrayProto) vs <;> rfl
    | _ => rfl
  | length b a =>
    rw [rejected,Attempt.range]
    apply Flow.Linear.Gate.value (object_effect b h)
    intro i t
    rw [effect]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (atom_effect a t)
    intro v ready
    rw [effect]
    apply found
    intro o
    apply Flow.Linear.Gate.after (SearchScripts.SearchFlow.resize_read o v ready)
    intro out
    cases out <;> rfl

theorem failed_iff {op h t} :
    Runs machine (rejected op) h () t ↔ Range h op t :=
  (Flow.Linear.Commands.exact_run (rejected_effect op h)).trans (range_iff op)

theorem length_failure {b a h t} :
    Runs machine (rejected (.length b a)) h () t ↔
      ∃ i next v o old n, Runs machine (object b) h i next ∧ isArray next i = true ∧
        Runs machine (atom a) next v t ∧ t.node i = some o ∧ Arrays.lengthOf o = some (old,true) ∧
        toNumber t v = some n ∧ Arrays.asLength n = none := by
  rw [failed_iff]
  constructor
  · intro err
    cases err with
    | update seen array evaluated node valid number bad =>
      refine ⟨_,_,_,_,_,_,?_,array,?_,node,valid,number,bad⟩
      · rw [Flow.Linear.runs_iff,object_effect,seen]
      · rw [Flow.Linear.runs_iff,atom_effect,evaluated]
  · rintro ⟨i,next,v,o,old,n,seen,array,evaluated,node,valid,number,bad⟩
    rw [Flow.Linear.runs_iff,object_effect] at seen
    rw [Flow.Linear.runs_iff,atom_effect] at evaluated
    exact .update seen array evaluated node valid number bad

theorem constructor_failure {ctor xs h t} :
    Runs machine (rejected (.construct (.invoke ctor xs))) h () t ↔
      Runs machine (construct xs) h none t := by
  rw [failed_iff,construct_iff]
  constructor
  · intro failure
    cases failure with
    | construct ran err => exact ⟨_,ran,err⟩
  · rintro ⟨vs,ran,err⟩
    exact .construct ran err

end JsProof.Test262.ArrayScripts.ArrayFlow

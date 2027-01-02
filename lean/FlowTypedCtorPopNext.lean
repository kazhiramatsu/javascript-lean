import FlowTypedCtorPopArray
import FlowLinearOptional

/-! The replacement next reads length, resolves pop and then calls it.
The done test is based on the original length. Its result packet uses
the heap after the ordinary pop mutation, also when done is true. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPopComposition
open TypedCtorPop
open TypedCtorObject (Memory answer)
open TypedStaticGate.Id (src iter openIt)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code machine expansion effect sequence fetch)
open Flow (Runs)
open GeneratorMeta (V)
variable {h t : Memory} {v : V} {p : TypedCtorPop.Program}
open Flow.Linear (lookup_eq continue_eq emit)
open Flow.EditSchedule (ends walk walked)
open IteratorPlan (staticRead)
open Objects.Assign (lengthKey)
open GeneratorMeta (key)
open Objects.ArrayEdit (Trace)

def remove : Code Memory V :=
  (ends edits .pop (.object values) []).bind fun
    | .normal plan => (walk edits plan.script).bind fun receipt =>
      match receipt.result with
      | .normal () => .done plan.answer
      | _ => .blocked "incomplete pop edits"
    | _ => .blocked "incomplete pop preparation"

theorem remove_iff : Runs machine remove h v t ↔ pop h = some (v,t) := by
  rw [← pop_iff,remove,Runs.bind_iff]
  constructor
  · rintro ⟨status,mid,first,tail⟩
    cases status with
    | normal plan =>
      obtain ⟨⟨status,heap,actions⟩,last,ran,done⟩ := Runs.bind_iff.mp tail
      have eq := (Flow.EditSchedule.back edits_model ran).2
      dsimp only at eq
      cases eq
      cases status with
      | normal u =>
        cases u
        cases done
        exact ⟨_,_,_,Flow.VM.execution_iff.mpr first,Flow.VM.execution_iff.mpr ran,rfl⟩
      | _ => cases done
    | _ => cases tail
  · rintro ⟨plan,mid,actions,first,last,rfl⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp first,
      Runs.bind (Flow.VM.execution_iff.mp last) .done⟩

theorem remove_effect (h : Memory) : effect remove h = pop h :=
  Flow.Linear.effect_of_implements remove_iff h

def move : Code Memory (Objects.Completion V) :=
  .read fun h =>
  fetch (staticRead h values lengthKey) fun
    | .primitive (.number n) =>
      let done := n.strictEqual (.ofNat 0)
      fetch (staticRead h values (key "pop")) fun
      | .object method =>
        Flow.Linear.insist (decide (method = popFn)) <|
        remove.bind fun item =>
          if done then
            Flow.Linear.insist (decide (item = .undef)) (emit fun t => answer t none)
          else emit fun t => answer t (some item)
      | _ => .blocked "expected pop function"
    | _ => .blocked "expected numeric length"

theorem move_effect (h : Memory) : effect move h = advanced h := by
  rw [move,effect,advanced]
  apply lookup_eq
  intro size
  cases size with
  | primitive d =>
    cases d with
    | number n =>
      dsimp only
      apply lookup_eq
      intro member
      cases member with
      | object fn =>
        rw [Flow.Linear.test]
        apply continue_eq
        intro _
        rw [sequence,remove_effect]
        apply continue_eq
        rintro ⟨item,t⟩
        dsimp only
        cases n.strictEqual (.ofNat 0) with
        | false => rfl
        | true =>
          rw [ite_eq_left rfl,ite_eq_left rfl,Flow.Linear.test]
          rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

def nextMethod : Code Memory (Objects.Completion V) :=
  Flow.Linear.onBlocked move (emit TypedCtorObject.unsupported)

theorem next_effect (h : Memory) :
    effect nextMethod h = some (call replacement (.object iter) [] h) := by
  rw [nextMethod,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,move_effect]
  change _ = some ((advanced h).getD (TypedCtorObject.unsupported h))
  cases advanced h <;> rfl

def NextMatches :=
  ∀ mem : Memory, Flow.VM.Trace expansion (Flow.VM.start nextMethod mem)
    (Flow.VM.start (.done (call replacement (.object iter) [] mem).1)
      (call replacement (.object iter) [] mem).2)

theorem next_matches : NextMatches := fun h => Flow.Linear.trace_iff.mpr (next_effect h)

end JsProof.Test262.TypedCtorPopComposition

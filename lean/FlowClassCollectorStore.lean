import FlowClassCollectorBoundary

/-! Expose the indexed write separately from the explicit final length assignment for the decoded case. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.CallbackPush
open Objects
open Objects.Assign (lengthKey indexKey)
open Objects.Arrays (maxLength lengthDesc lengthOf withLength writeElement)
open Objects.Strings.CallbackLog (Pushed push)
open Linear (Code machine effect fetch)
open Linear.Commands (receipt)
variable {S : Type} {h t : Heap S} {i : ObjectId} {n : Nat} {v : Objects.Value}
  {o p : Object}

def writeDecoded (i : ObjectId) (n : Nat) (v : Objects.Value) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    fetch (indexed o n v) fun p =>
      .write (h.setNode i p) <| .read fun t =>
        .write (t.setNode i (withLength p (n+1) true)) (.done ())

theorem write_decoded (h : Heap S) (i n v) :
    effect (writeDecoded i n v) h =
      (do
        let o ← h.node i
        let p ← decoded o n v
        return h.setNode i p).map receipt := by
  rw [writeDecoded,effect,Linear.lookup]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,decoded]
    rw [Linear.lookup]
    cases indexed o n v with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect,effect,effect,double_write]
      rfl

theorem decoded_run :
    Runs machine (writeDecoded i n v) h () t ↔
      ∃ o p, h.node i = some o ∧ Pushed o n v p ∧ t = h.setNode i p := by
  rw [Linear.runs_iff,write_decoded]
  constructor
  · intro yes
    obtain ⟨_,hit,eq⟩ := Assign.map_some yes
    cases eq
    obtain ⟨o,old,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨p,change,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨o,p,old,decoded_iff.mp change,rfl⟩
  rintro ⟨o,p,old,w,rfl⟩
  rw [old]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [decoded_iff.mpr w]
  rfl

end JsProof.Flow.CallbackPush

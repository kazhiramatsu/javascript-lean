import Test262TypedArrayDelete

/-! Failed deletions, integer-indexed deletions and unrelated objects
have precise frame properties. If the same script succeeds in both
modes, every checked delete in such a history succeeded outright. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete
open Objects TypedArrayIndex
open TypedArrayOrdinary (Store)

theorem Removal.failed (done : Removal a h key false t) : t = h := by
  cases done <;> rfl

theorem Removal.frame (done : Removal a h key result t) : t.extra = h.extra ∧
    ∀ id, id ≠ 0 → t.node id = h.node id := by
  cases done with
  | configurable => exact ⟨rfl,fun _ ne => Heap.node_setNode_other _ ne _⟩
  | _ => exact ⟨rfl,fun _ _ => rfl⟩

theorem Removal.numeric (done : Removal a h key result t)
    (tag : Classified key (.numeric n)) : t = h ∧ result = (a.descriptor n).isNone := by
  have ok := done.run
  rw [removeAt,tag.run] at ok
  have pair : ((a.descriptor n).isNone,h) = (result,t) := Option.some.inj ok
  exact ⟨congrArg Prod.snd pair.symm,congrArg Prod.fst pair.symm⟩

theorem completion_eq (b : Bool) :
    completion false b = completion true b ↔ b = true := by
  cases b <;> decide

def permitted (strict : Bool) : Instruction → Prop
  | .change _ => True
  | .delete _ expected => ∃ yes, completion strict yes = expected

theorem One.mode (done : One a strict arg h cmd t) : permitted strict cmd := by
  cases done with
  | change => trivial
  | delete => exact ⟨_,rfl⟩

theorem History.mode (trace : History a strict arg h commands t) :
    ∀ cmd ∈ commands, permitted strict cmd := by
  induction trace with
  | nil => intro _ hit;cases hit
  | cons one _ ih =>
    intro op hit
    cases hit with
    | head => exact one.mode
    | tail _ later => exact ih _ later

theorem History.both (sloppy : History a false arg h commands t)
    (strict : History b true other before commands after)
    (hit : Instruction.delete ref result ∈ commands) : result = .normal true := by
  obtain ⟨x,left⟩ := sloppy.mode _ hit
  obtain ⟨y,right⟩ := strict.mode _ hit
  have same := left.trans right.symm
  cases x <;> cases y <;> cases same
  exact left.symm

end JsProof.Test262.TypedArrayDelete

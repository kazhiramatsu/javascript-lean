import FlowDataViewResizeMemory

/-!
Each attempt records the state immediately after resize separately
from the state after an optional byte write. Rejecting the resize is
not a reason to skip the following access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewResizeComposition
open Objects Objects.Resizable Objects.DataViews Flow.Linear DataViewResize

variable {s : Setup} {b t : Block} {id : ObjectId} {n : Nat} {r strict : Bool} {c : Call}
  {entry : Attempt} {e : Event} {p : DataViewResize.Program} {decision : Schedule}
  {record : DataViewResize.Trace}


def attempt (s : Setup) (req : Attempt) (r : Bool) : Code Block Event :=
  (adjust bufferId req.size r).bind fun ok =>
    .read fun changed =>
      (operate s req.call).bind fun outcome =>
        .done ⟨ok,changed,outcome⟩

theorem attempt_eq (s : Setup) (entry : Attempt) (r : Bool) (b : Block) :
    effect (attempt s entry r) b = (trial s b entry r).map fun e => (e,e.after) := by
  rw [attempt,Flow.Linear.sequence,adjust_eq,trial]
  dsimp only [Bind.bind,Option.bind]
  rw [effect,Flow.Linear.sequence,operate_eq]
  cases execute s (Resizable.resize bufferId b entry.size r).2 entry.call <;> rfl

theorem receipt {x : Option Event} :
    x.map (fun a => (a,a.after)) = some (e,t) ↔ x = some e ∧ t = e.after := by
  cases x with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some a =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩;cases eq;rfl

theorem attempt_iff (valid : entry.valid = true) :
    Run (attempt s entry r) b e t ↔ Occurs s b entry r e ∧ t = e.after := by
  rw [Run,DataViewFlow.Trace,trace_iff,attempt_eq,receipt,trial_iff valid]

theorem refused (valid : entry.valid = true) (done : Run (attempt s entry r) b e t)
    (failed : e.success = false) :
    e.changed = b ∧ Executes s b entry.call e.effect ∧ t = e.effect.commit b := by
  obtain ⟨ok,rfl⟩ := (attempt_iff valid).mp done
  obtain ⟨prior,ran⟩ := ok.refused failed
  exact ⟨prior,ran,congrArg e.effect.commit prior⟩

theorem shrunk (valid : entry.valid = true) (done : Run (attempt s entry r) b e t)
    (success : e.success = true) (small : entry.size < s.endByte) (consistent : entry.call.agrees = true) :
    e.effect = .failed .bounds ∧ t = e.changed ∧ t.size = entry.size := by
  obtain ⟨ok,rfl⟩ := (attempt_iff valid).mp done
  exact ok.shrunk success small consistent

def compareResult (s : Setup) (x : Check) (r : Bool) : Code Block Event :=
  (attempt s x.actual r).bind fun e => insist (equalValue e x.expected) (.done e)

theorem compare_iff {x : Check} (valid : x.actual.valid = true) :
    Run (compareResult s x r) b e t ↔
      Occurs s b x.actual r e ∧ e.effect.reply = .ok x.expected.eval ∧ t = e.after := by
  rw [Run,DataViewFlow.Trace,trace_iff,compareResult,Flow.Linear.sequence,attempt_eq]
  rw [← and_assoc,← DataViewResize.check_iff valid,← receipt,Check.run]
  cases trial s b x.actual r with
  | none => rfl
  | some y =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    cases equalValue y x.expected <;> rfl

end JsProof.Test262.DataViewResizeComposition

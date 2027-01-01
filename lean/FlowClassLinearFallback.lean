import FlowLinear

/-! Some profiles use a partial inner interpreter and an explicit
    fallback on an unsupported inner operation. Compile that convention
    structurally. An actual throw is a returned completion, never a
    blocked plan and therefore never a reason to undo a write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear
open Effect (Implements)

variable {W A : Type} {x : Code W A} {f : Effect.Step W A}

theorem effect_of_implements (ok : Implements machine x f) (s : W) :
    effect x s = f s := by
  cases first : effect x s with
  | some p => cases p; exact (ok.mp (runs_iff.mpr first)).symm
  | none =>
    cases second : f s with
    | none => rfl
    | some p =>
      cases p
      have contradiction := runs_iff.mp (ok.mpr second)
      rw [first] at contradiction
      cases contradiction

def resumeBlocked (fail : Code W A) : Code W A → Code W A
  | .done a => .done a
  | .blocked _ => fail
  | .read k => .read fun s => resumeBlocked fail (k s)
  | .write s code => .write s (resumeBlocked fail code)
  | .request q _ => nomatch q

def onBlocked (x fail : Code W A) : Code W A :=
  .read fun s => resumeBlocked (.write s fail) x

theorem resume_effect (x fail : Code W A) (s saved : W) :
    effect (resumeBlocked (.write saved fail) x) s =
      match effect x s with
      | none => effect fail saved
      | some pair => some pair := by
  induction x generalizing s with
  | done | blocked => rfl
  | read k ih => exact ih s s
  | write u _ ih => exact ih u
  | request q _ => exact nomatch q

theorem onBlocked_iff {bad : Code W A} {b : Effect.Step W A}
    (body : Implements machine x f) (fail : Implements machine bad b) :
    Implements machine (onBlocked x bad) (fun s =>
      match f s with
      | none => b s
      | some pair => some pair) := by
  intro s a t
  rw [runs_iff,onBlocked,effect,resume_effect,effect_of_implements body,
    effect_of_implements fail]

end JsProof.Flow.Linear

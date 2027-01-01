import FlowClassOrderProbe
import FlowClassEvents
import FlowSeries

/-! Retain the complete creation order separately from the later
    enumeration order. A repeated key still has an installation event. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedOrder.OrderFlow
open Values Objects Classes.ClassFlow
open Classes (Store)
open Classes.WithComputed (constantBody applyAccess)
open Flow (Runs)

variable {h t : Store} {env : Env} {f : Frame}

def members (env : Env) (f : Frame) := Flow.Events.compile (item env f)
def tests (env : Env) (f : Frame) := Flow.Series.compile (verify env f)

theorem members_iff {xs log} :
    Runs machine (members env f xs) h log t ↔ Installed env f h xs log t := by
  induction xs generalizing h log with
  | nil =>
    constructor
    · intro ran;cases ran;exact .done
    · intro installed;cases installed;exact .done
  | cons x xs ih =>
    rw [members,Flow.Events.cons]
    constructor
    · rintro ⟨_,_,_,one,tail,rfl⟩
      obtain ⟨name,installed⟩ := item_iff.mp one
      exact .step name installed (ih.mp tail)
    · intro installed
      cases installed with
      | step name defined tail =>
        exact ⟨_,_,_,item_iff.mpr ⟨name,defined⟩,ih.mpr tail,rfl⟩

theorem tests_iff {xs} :
    Runs machine (tests env f xs) h () t ↔ Observed env f h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ran;cases ran;exact .done
    · intro checked;cases checked;exact .done
  | cons x xs ih =>
    rw [tests,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      exact .step (verify_iff.mp one) (ih.mp tail)
    · intro checked
      cases checked with
      | step seen tail => exact ⟨_,verify_iff.mpr seen,ih.mpr tail⟩

def Eval {α : Type} (op : ProgramStep α) (h : Store) (result : α) (t : Store) :=
  Flow.VM.Trace expand (Flow.VM.start op h) (Flow.VM.start (.done result) t)

theorem append_members {xs ys log} :
    Eval (members env f (xs ++ ys)) h log t ↔
      ∃ a mid b, Eval (members env f xs) h a mid ∧
        Eval (members env f ys) mid b t ∧ log = a ++ b :=
  Flow.Events.trace_append

theorem append_tests {xs ys} :
    Eval (tests env f (xs ++ ys)) h () t ↔
      ∃ mid, Eval (tests env f xs) h () mid ∧ Eval (tests env f ys) mid () t :=
  Flow.Series.trace_append

end JsProof.Test262.ComputedOrder.OrderFlow

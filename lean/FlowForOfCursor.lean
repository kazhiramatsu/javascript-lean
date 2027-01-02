import FlowForOfPump
import Test262ForOfGenerator

/-!
A generator starts at its first pull and advances only when resumed.
Closing a suspended cursor skips any trailing throw and runs the
pending finalizer once. Closing before entry never runs that finalizer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Cursor Stage Scalar Pull Exit Client Source Final Body)
variable {S : Type} {g t : Cursor}
variable {A B : Type}


def openBody : Code Cursor Unit :=
  .read fun g => if g.stage = .initial then
    .write {g with opened := g.opened+1} (.done ())
  else .done ()

theorem open_eq (g : Cursor) : effect openBody g = some ((),g.enter) := by
  rw [openBody,effect,Cursor.enter]
  by_cases first : g.stage = .initial
  · rw [ite_eq_left first,ite_eq_left first];rfl
  · rw [ite_eq_right first,ite_eq_right first];rfl

def finish : Code Cursor Unit :=
  .read fun g =>
    let final := if g.code.cleanup then g.finalized+1 else g.finalized
    .write {g with stage := .completed, code := {g.code with values := []}, finalized := final}
      (.done ())

theorem finish_eq (g : Cursor) : effect finish g = some ((),g.endBody) := rfl

def pull : Code Cursor Pull :=
  .read fun g => if g.stage = .completed then .done .done
    else openBody.bind fun _ => match g.code.values with
      | [] => finish.bind fun _ => match g.code.poison with
        | none => .done .done
        | some e => .done (.failed e)
      | x::xs => .read fun t =>
        .write {t with stage := .suspended,code := {g.code with values := xs}} (.done (.item x))

theorem pull_eq (g : Cursor) : effect pull g = some g.pull := by
  rw [pull,effect,Cursor.pull]
  by_cases completed : g.stage = .completed
  · rw [ite_eq_left completed,ite_eq_left completed];rfl
  rw [ite_eq_right completed,ite_eq_right completed,sequence,open_eq]
  cases g.code.values with
  | nil => cases g.code.poison <;> rfl
  | cons => rfl

def interrupt : Code Cursor Unit :=
  .read fun g => .write {g with returns := g.returns+1} (
    match g.stage with
    | .suspended => finish
    | .completed => .done ()
    | .initial => .read fun u =>
      .write {u with stage := .completed,code := {u.code with values := []}} (.done ()))

theorem interrupt_eq (g : Cursor) : effect interrupt g = some ((),g.close) := by
  rw [interrupt,effect,Cursor.close];cases g.stage <;> rfl

theorem interrupt_iff : Trace interrupt g () t ↔ g.close = t := by
  rw [Trace,trace_iff,interrupt_eq,Option.some.injEq,Prod.mk.injEq,and_iff_right rfl]

theorem returned (paused : g.stage = .suspended) (run : Trace interrupt g () t) :
    t.stage = .completed ∧ t.returns = g.returns+1 ∧ t.opened = g.opened ∧
    t.finalized = (if g.code.cleanup then g.finalized+1 else g.finalized) ∧
    Trace pull t .done t := by
  cases interrupt_iff.mp run
  obtain ⟨stage,count,opened,finalized,done⟩ := ForOf.close_suspended g paused
  exact ⟨stage,count,opened,finalized,trace_iff.mpr ((pull_eq _).trans (congrArg some done))⟩

end JsProof.Test262.ForOfComposition

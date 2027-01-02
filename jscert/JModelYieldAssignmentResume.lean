import JModelYieldAssignmentKey
import JModelYieldAssignmentEnter

/-!
An ordinary resumption writes through the saved target. It restores the original operand for assignment expressions and protects a surrounding loop from failures in the resumed write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

open AssignmentComposition (many many_exact check check_exact)
open BindingComposition (protecting protect_exact closed)

def finishLoop (b : Body) (counter : String) (outer : Cursor) : Code Unit :=
  let line := fun o => atomStep (Yielding.inBody counter o)
  next (many line b.inside) fun _ =>
    next (atomStep (step true outer)) fun
      | none => many line b.after
      | _ => .blocked "iterator not exhausted"

theorem finishLoop_exact (b : Body) (counter : String) (outer : Cursor) :
    Exact machine (finishLoop b counter outer) (Yielding.finishLoop b counter outer) := by
  rw [finishLoop,Yielding.finishLoop]
  apply chain (many_exact (fun _ => atomic _) _); intro _
  apply chain (atomic _)
  intro item
  cases item with
  | none => exact many_exact (fun _ => atomic _) _
  | some => exact unavailable

def proceed (d : Bool) (b : Body) (s : Suspended) (v : Destructuring.Value) : Code Unit :=
  match b.form,s.loop with
  | .assignment result source,none =>
    next (atomStep (readName source)) fun operand =>
      next (continueAt d s.pause v) fun _ =>
        next (atomStep (initLocal result operand)) fun _ => many (check false) b.after
  | .loop count,some outer =>
    protecting outer (continueAt d s.pause v) (finishLoop b count outer)
  | _,_ => .blocked "incompatible continuation"

theorem proceed_exact (d : Bool) (b : Body) (s : Suspended) (v : Destructuring.Value) :
    Exact machine (proceed d b s v) (Yielding.proceed d b s v) := by
  rw [proceed,Yielding.proceed]
  cases b.form with
  | assignment =>
    cases s.loop with
    | none =>
      apply chain (atomic _); intro _
      apply chain (continue_exact _ _ _); intro _
      apply chain (atomic _); intro _
      exact many_exact (check_exact false) _
    | some => exact unavailable
  | loop =>
    cases s.loop with
    | none => exact unavailable
    | some outer => exact protect_exact outer closed (continue_exact _ _ _) (finishLoop_exact _ _ _)

def resume (d : Bool) (b : Body) (s : Suspended) : Yielding.Request → Code Destructuring.Value
  | .leave v => leave s.active v
  | .next v => next (proceed d b s v) fun _ => .done (.ok .undef)

theorem resume_exact (d : Bool) (b : Body) (s : Suspended) (op : Yielding.Request) :
    Exact machine (resume d b s op) (Yielding.request d b s op) := by
  cases op with
  | leave => exact leave_exact _ _
  | next => exact chain (proceed_exact _ _ _ _) fun _ => value _

end JsProof.JSCert.Registered.YieldAssignment

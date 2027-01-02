import JModelYieldAssignmentRequest
import JModelPipeline

/-!
The observed source contains both requests. Only normal completion with every assertion checked can reach the final state. The same program also reproduces all intermediate exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

open AssignmentComposition (many many_exact check check_exact)

def program (d : Bool) (p : Yielding.Task) : Code Unit :=
  next (setup p) fun _ =>
    next (first d p.body) fun saved =>
      next (publish p.first .undef false) fun _ =>
        next (many (check false) p.between) fun _ =>
          next (second d p saved) fun _ => many (check false) p.after

theorem program_exact (d : Bool) (p : Yielding.Task) :
    Exact machine (program d p) (Yielding.execute d p) := by
  rw [program,Yielding.execute]
  apply chain (setup_exact _); intro _
  apply chain (first_exact _ _); intro _
  apply chain (publish_exact _ _ _); intro _
  apply chain (many_exact (check_exact false) _); intro _
  apply chain (second_exact _ _ _); intro _
  exact many_exact (check_exact false) _

def Trace (d : Bool) (p : Yielding.Task) (t : Destructuring.State) :=
  BindingComposition.Evaluates (program d p) p.begin (.ok ()) t

variable {strict : Bool} {p : Yielding.Task} {t u : Destructuring.State}

theorem run_iff : Trace strict p t ↔ Yielding.Run strict p t :=
  (Flow.Effect.Implements.trace (program_exact _ _)).trans Yielding.run_iff

theorem unique (x : Trace strict p t) (y : Trace strict p u) : t = u :=
  (run_iff.mp x).unique (run_iff.mp y)

theorem checked : p.all = true ↔ ∀ d, ∃ t, Trace d p t := by
  rw [Yielding.both_iff]
  exact forall_congr' fun _ => exists_congr fun _ => run_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    Yielding.Pass strict src ↔ Accepted sys w Write.lexAll Yielding.parse strict src
      (fun p => ∃ t, Trace strict p t) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,t,lex,read,ok⟩
    exact ⟨ts,p,lex,read,t,run_iff.mpr ok⟩
  · rintro ⟨ts,p,lex,read,t,ok⟩
    exact ⟨ts,p,t,lex,read,run_iff.mp ok⟩

end JsProof.JSCert.Registered.YieldAssignment

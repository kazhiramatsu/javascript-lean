import JModelAsyncResume

/-!
The one-realm loop keeps the same replacement target. The two-realm
program also observes the creator's counter on both sides of suspension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncCounter
open AsyncMachine Flow.Linear Test262
open AsyncConstruct.Foreign (Script End fresh Exact wanted parseSource)

variable {W : Type}

def executes (w : W) : Script → Prop
  | .loop tests =>
    tests ≠ [] ∧ ∃ t, Ends (Cell.right.embed (AsyncRealm.Star.plan tests))
      (w,fresh) (tests.map wanted) (w,t)
  | .effect source expected =>
    ∃ e : End, Ends (Cell.right.embed (session source)) (w,fresh,{})
      e.ready (w,e.heap,e.tasks) ∧ Exact e expected

theorem executes_iff {p : Script} {w : W} : executes w p ↔ p.Success := by
  cases p with
  | loop tests =>
    rw [executes,Script.Success]
    refine and_congr_right fun _ => exists_congr fun _ => ?_
    rw [preserved,and_iff_right rfl,AsyncRealm.Star.exact_run]
  | effect source expected =>
    rw [executes,Script.Success]
    refine exists_congr fun _ => and_congr_left fun _ => ?_
    rw [preserved,and_iff_right rfl,session_iff]

theorem file {Q R : Type} {sys : Flow.System W Q R} {w : W}
    {count : Nat} {mode : Bool} {src : String} :
    AsyncConstruct.Foreign.Pass count mode src ↔
    Accepted sys w AsyncConstruct.lexAll parseSource mode src
      (fun p => p.realms = count ∧ executes w p) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => executes_iff.symm

end JsProof.JSCert.Registered.AsyncCounter

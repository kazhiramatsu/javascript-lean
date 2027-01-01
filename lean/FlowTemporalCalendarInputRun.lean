import FlowTemporalCalendarInputTwice
import FlowTemporalCalendarInputReject

/-!
Five source forms share one environment and Temporal world machine.
The only local retained in this profile is the reassigned argument.
The equivalence below fixes the environment and the whole final world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInputComposition
open Objects Objects.Temporal TemporalCalendarInput
open TemporalInvalid (Realm Ready text)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalCalendar (Cell Row Sample)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalFuture (calendarIndex literals)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalCalendarInput.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x y : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
  {a : Intrinsics} {q : Route} {l d : List Literal} {arg : V} {fault : Fault}
open TemporalTextComposition (pick pick_iff)
open TemporalFutureComposition (resolve resolve_iff gate gate_iff Enters getter getter_iff)
open TopLevel (Env)
variable {e b : Env} {scriptBody : Script}


def scriptPlan (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) : Script → CodePair S
  | .once x => Flow.Counter.right (success strict global env r a q i x)
  | .again x y => twice strict global env r a q i x y
  | .bad f rows => Flow.Counter.right (failures strict global env r a q i f rows)
  | .values xs => Flow.Counter.right (results strict global env r a q i xs)
  | .spread => Flow.Counter.right (both strict global r a i q)

def after (e : Env) : Script → Env
  | .again x y => secondEnv e x y
  | _ => e

theorem right_iff {A : Type} {op : Code S A} {out : A} :
    Flow.Counter.Trace (Flow.Counter.right op) (e,w) out (b,t) ↔
      b = e ∧ Runs TemporalWorld.system op w out t :=
  Flow.Counter.right_iff.trans (and_congr eq_comm trace_iff)

theorem script_iff (ok : legal q scriptBody = true) :
    Flow.Counter.Trace (scriptPlan strict global env r a q i scriptBody) (e,w) () (b,t) ↔
      b = after e scriptBody ∧ Run strict env r a q i w t scriptBody := by
  cases scriptBody with
  | once x =>
    rw [scriptPlan,right_iff,success_iff,and_iff_right (show CalendarInput.usesISO q.method x = true from ok)]
    rfl
  | again x y =>
    rw [legal,Bool.and_eq_true] at ok
    exact twice_iff ok.1
  | bad f rows =>
    rw [scriptPlan,right_iff,failures_iff]
    rfl
  | values xs =>
    rw [legal,Bool.and_eq_true] at ok
    rw [scriptPlan,right_iff,results_iff ok.2]
    rfl
  | spread =>
    rw [scriptPlan,right_iff,both_iff]
    rfl

end JsProof.Test262.TemporalCalendarInputComposition

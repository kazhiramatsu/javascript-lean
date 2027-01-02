import FlowEvalVisibilityExecute
import Test262EvalOtherRealm

/-!
Select the component by resolving an interned callee. Home and foreign
object numbers occupy distinct stores. All effects, including abrupt
ones, stay in the selected realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalOtherRealmComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root)
open EvalCellsComposition (readValue readValue_iff readValue_eq absent absent_eq
  publish publish_eq declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh initial entry programBody)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code : Text}
  {c : EvalResult.Completion} {callee : Nat} {p : EvalOtherRealm.Program}

def lane (r : Realm) : Projection Store Realms :=
  projection (fun s => s.atRealm r) (fun s => s.write r)
    (fun s t => EvalOtherRealm.read_after s r t)
    (fun s => by cases r <;> rfl)
    (fun s _ _ => by cases r <;> rfl)

def atRealm {A : Type} (r : Realm) (step : Code Store A) : Code Realms A :=
  (lane r).lift id step

theorem at_eq {A : Type} (r) (step : Code Store A) (w) :
    effect (atRealm r step) w = (effect step (w.atRealm r)).map fun result =>
      (result.1,w.write r result.2) := lift_eq (lane r) id step w

theorem at_iff {A : Type} {step : Code Store A} {a : A} {r} :
    Trace (atRealm r step) w a z ↔
      Trace step (w.atRealm r) a (z.atRealm r) ∧ w.write r (z.atRealm r) = z :=
  lift_trace (lane r)

theorem preserved {A : Type} {step : Code Store A} {a : A} {r q}
    (run : Trace (atRealm r step) w a z) (diff : r ≠ q) :
    z.atRealm q = w.atRealm q := by
  have fixed := (at_iff.mp run).2
  exact (congrArg (fun s : Realms => s.atRealm q) fixed.symm).trans
    (EvalOtherRealm.isolated _ _ _ _ diff)

variable {P : Type} {e : EvalResult.Engine P Store} {emit : EvalTransfer.Compiler P Store}

def indirect (e : EvalResult.Engine P Store) (emit : EvalTransfer.Compiler P Store)
    (callee : Nat) (code : Text) (caller : Bool) : Code Realms EvalResult.Completion :=
  fetch (reference callee) fun hit =>
    require (hit.2 = evalId)
      (atRealm hit.1 (EvalTransfer.perform e emit true ⟨caller,false⟩ (.primitive (.text code))))

theorem routed {r : Realm} (ref : reference callee = some (r,evalId)) :
    Trace (indirect e emit callee code caller) w c z ↔
      Trace (EvalTransfer.perform e emit true ⟨caller,false⟩ (.primitive (.text code)))
        (w.atRealm r) c (z.atRealm r) ∧ w.write r (z.atRealm r) = z := by
  rw [indirect,ref]
  exact at_iff

def dispatch := indirect (EvalVisibility.engine .noLeak) (EvalVisibilityComposition.emit .noLeak)

theorem dispatch_eq (callee code caller w) :
    effect (dispatch callee code caller) w = EvalOtherRealm.dispatch callee code caller w := by
  rw [dispatch,indirect,EvalOtherRealm.dispatch]
  apply lookup_eq
  rintro ⟨r,k⟩
  rw [require_eq]
  apply continue_eq
  intro _
  rw [at_eq,EvalTransfer.perform_eq (EvalVisibilityComposition.modeled _)]
  cases EvalResult.perform (EvalVisibility.engine .noLeak) true
    ⟨caller,false⟩ (.primitive (.text code)) (w.atRealm r) <;> rfl

theorem dispatch_iff : Trace (dispatch callee code caller) w c z ↔
    EvalOtherRealm.Called callee code caller w c z := by
  rw [Trace,trace_iff,dispatch_eq,EvalOtherRealm.dispatch_iff]

theorem untouched (ok : Trace (dispatch otherEvalRef code caller) w c z) :
    z.home = w.home := EvalOtherRealm.no_leak (dispatch_iff.mp ok)

end JsProof.Test262.EvalOtherRealmComposition

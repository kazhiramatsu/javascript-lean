import FlowClassProxyOriginTrap

/-! A proxy-imposed TypeError is attributed to the caller.
    Exceptions from the trap retain their handler origin. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyOrigin.OriginFlow
open Objects
open GeneratorMeta (V key)
open Flow.Linear (effect machine sequence fetch insist lookup test)
open Flow.Linear.Commands (receipt)

def finishChoice (caller : Nat) : Choice → Code Effect
  | .revoked m => .done ⟨m,.raised .revoked,none⟩
  | .invalid m => .done ⟨m,.raised .notCallable,none⟩
  | .trap op b => body caller op b

theorem finished (caller c s) :
    effect (finishChoice caller c) s = (finish s.target c).map (commit caller s) := by
  cases c with
  | revoked | invalid => rfl
  | trap => exact body_effect ..

def perform (caller : Nat) (op : Request) : Code Effect :=
  (route op).bind (finishChoice caller)

theorem performed (caller op s) :
    effect (perform caller op) s = (invoke s op).map (commit caller s) := by
  rw [perform,sequence,routed,invoke]
  cases resolve s op with
  | none => rfl
  | some c => exact finished caller c s

theorem invoked {caller op s e t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (perform caller op) s)
      (Flow.VM.start (.done e) t) ↔ Invokes s op e ∧ t = e.commit caller s := by
  rw [Flow.Linear.trace_iff,performed,← invoke_iff]
  cases invoke s op with
  | none => exact ⟨(fun e => nomatch e),fun ⟨e,_⟩ => nomatch e⟩
  | some x =>
    constructor
    · intro eq
      cases eq
      exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩
      cases eq
      rfl

def realm (caller handler : Nat) : Cause → Nat
  | .callback => handler
  | _ => caller

theorem saved_on_failure {caller op s e t d c}
    (ran : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (perform caller op) s)
      (Flow.VM.start (.done e) t)) (recorded : e.capture = some d)
    (failed : e.decision = .raised c) :
    t.saved = some (caller,d) ∧ t.target = s.target ∧
      e.origin caller s.plan.origin.handler =
        realm caller s.plan.origin.handler c := by
  rw [(invoked.mp ran).2,Effect.commit,recorded,Effect.origin,failed]
  cases c <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ProxyOrigin.OriginFlow

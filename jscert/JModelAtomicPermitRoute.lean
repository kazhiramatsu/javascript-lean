import JModelAtomicEvents
import Test262AtomicPermit

/-!
Apply CanBlock only at the pending synchronous wait. Every earlier
conversion event is published. The pending continuation remains arbitrary,
so a rejection does not rely on a particular queue or memory model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicPermitRoute
open Test262 Test262.AtomicPermit
open AtomicWaitGate (Answer Layout Declarations Call Event Record Resume)
open WaitEvents (Outcome ResumePlan)
open AsyncMachine (Ends)
variable {S : Type} {s t : S} {l : Layout} {defs : Declarations}
    {c : AtomicWaitGate.Call} {flag : Bool} {mark : AtomicWaitGate.Record S}
    {ops : Resume S} {v : Outcome} {a : Answer} {log : List Event}

def route (flag : Bool) (l : Layout) (defs : Declarations) (c : AtomicWaitGate.Call)
    (mark : AtomicWaitGate.Record S) (k : ResumePlan S) :=
  WaitEvents.execute (restrict flag (c.route l defs)) mark k

theorem route_iff : Ends (route flag l defs c mark (WaitEvents.resume ops)) s v t ↔
    AtomicPermit.execute flag l defs c mark ops s = (v,t) := by
  rw [route,WaitEvents.dispatch,← AtomicPermit.sound,AtomicWaitGate.Route.replay]
  cases (restrict flag (c.route l defs)).next with
  | done a => rw [WaitEvents.answer,AsyncMachine.relation,Flow.Runs.done_iff,Prod.mk.injEq]
  | pending p => rw [WaitEvents.answer,WaitEvents.resume,AsyncMachine.action_iff,Option.some.injEq]

def Stops (flag : Bool) (l : Layout) (defs : Declarations) (c : AtomicWaitGate.Call)
    (a : Answer) (log : List Event) :=
  ∀ (T : Type) (mark : AtomicWaitGate.Record T) (k : ResumePlan T) s,
    Ends (route flag l defs c mark k) s a.value (log.foldl mark s)

theorem stopped : Stops flag l defs c a log ↔ AtomicPermit.Stops flag l defs c a log := by
  constructor
  · intro all T m k u
    exact route_iff.mp (all T m (WaitEvents.resume k) u)
  · intro all T m k u
    rw [route,WaitEvents.dispatch,AtomicPermit.stopped_iff.mpr all]
    exact AsyncMachine.relation.mpr .done

theorem disabled (big flag : Bool) :
    Stops flag (layout big) .none (call big) (.raised .typeError) (history big) ↔
      flag = false :=
  stopped.trans (only_denial big flag)

theorem enabled (big : Bool) (k : ResumePlan S) :
    Ends (route true (layout big) .none (call big) mark k) s v t ↔
      Ends (k (pending big)) ((history big).foldl mark s) v t := by
  rw [route,WaitEvents.dispatch,reached]
  rfl

end JsProof.JSCert.Registered.AtomicPermitRoute

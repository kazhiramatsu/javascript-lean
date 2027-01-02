import JModelAsyncWaitResolve

/-!
Execute the single and aggregate continuations on the same ledger.
Each route consumes the effects emitted by the waiter list in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitDelivery
open Test262 Test262.AsyncAtomicNotify
open AsyncAtomicImmediate (Ledger Assertion ResultLog reserved)
open AtomicNotify (Effect)
open Flow.Linear (Code machine)
open AsyncWaitEnroll (step_iff)
open AsyncWaitResolve (route route_iff inspect inspect_iff)
open Objects.Assign (bind_some_iff)
variable {s : Ledger} {n : Nat} {claims : List Assertion} {out : ResultLog}

def collect (n : Nat) (claims : List Assertion) : Code Ledger (List Async.Outcome) :=
  (AsyncWaitDrain.drain n []).bind fun vs =>
    (AsyncWaitClaims.analyze vs claims).bind fun _ => AsyncWaitReport.emit

theorem collect_iff : Flow.Runs machine (collect n claims) s out.reports out.ledger ↔
    discharge s n claims = some out := by
  rw [collect,Flow.Runs.bind_iff,discharge]
  constructor
  · rintro ⟨values,u,run,more⟩
    obtain ⟨v,checked,sent⟩ := step_iff.mp more
    exact bind_some_iff.mpr ⟨(u,values),AsyncWaitDrain.drain_iff.mp run,
      bind_some_iff.mpr ⟨v,AsyncWaitClaims.analyze_iff.mp checked,AsyncWaitReport.emit_iff.mp sent⟩⟩
  · intro h
    obtain ⟨⟨u,values⟩,run,more⟩ := bind_some_iff.mp h
    obtain ⟨v,checked,sent⟩ := bind_some_iff.mp more
    exact ⟨values,u,AsyncWaitDrain.drain_iff.mpr run,step_iff.mpr ⟨v,
      AsyncWaitClaims.analyze_iff.mpr checked,AsyncWaitReport.emit_iff.mpr sent⟩⟩

def resume (n : Nat) (xs : List Effect) (claims : List Assertion) :
    Route → Code Ledger (List Async.Outcome)
  | .single => AsyncWaitFeed.listeners.bind fun _ =>
    (route xs).bind fun _ => (inspect claims).bind fun _ => AsyncWaitReport.emit
  | .all => (AsyncWaitEnroll.all n).bind fun _ =>
    (route xs).bind fun _ => collect n claims

theorem direct_iff : Flow.Runs machine (resume 1 (signals 0 1) claims .single) reserved
    out.reports out.ledger ↔ Single claims out := by
  rw [resume,step_iff]
  constructor
  · rintro ⟨s,begin,rest⟩
    obtain ⟨t,fire,more⟩ := step_iff.mp rest
    obtain ⟨u,checked,last⟩ := step_iff.mp more
    obtain ⟨report,ok⟩ := single_total claims
    obtain ⟨_,_,_,opened,_,_,fired,_,tested,sent⟩ := ok.pending
    cases Option.some.inj (opened.symm.trans (AsyncWaitFeed.listeners_iff.mp begin))
    cases Option.some.inj (fired.symm.trans (route_iff.mp fire))
    cases Option.some.inj (tested.symm.trans (inspect_iff.mp checked))
    cases Option.some.inj (sent.symm.trans (AsyncWaitReport.emit_iff.mp last))
    exact ok
  · intro h
    obtain ⟨s,t,u,begin,_,_,fire,_,checked,last⟩ := h.pending
    exact ⟨s,AsyncWaitFeed.listeners_iff.mpr begin,step_iff.mpr ⟨t,route_iff.mpr fire,
      step_iff.mpr ⟨u,inspect_iff.mpr checked,AsyncWaitReport.emit_iff.mpr last⟩⟩⟩

theorem many_iff :
    Flow.Runs machine (resume (n+1) (signals 3 (n+1)) claims .all) reserved
      out.reports out.ledger ↔ Many (n+1) claims out := by
  rw [resume,step_iff]
  constructor
  · rintro ⟨s,begin,rest⟩
    obtain ⟨t,fire,more⟩ := step_iff.mp rest
    obtain ⟨report,ok⟩ := many_total n claims
    obtain ⟨_,_,opened,_,fired,_,_,sent⟩ := ok.pending
    cases Option.some.inj (opened.symm.trans (AsyncWaitEnroll.all_iff.mp begin))
    cases Option.some.inj (fired.symm.trans (route_iff.mp fire))
    cases Option.some.inj (sent.symm.trans (collect_iff.mp more))
    exact ok
  · intro h
    obtain ⟨s,t,begin,_,fire,_,_,more⟩ := h.pending
    exact ⟨s,AsyncWaitEnroll.all_iff.mpr begin,step_iff.mpr ⟨t,route_iff.mpr fire,collect_iff.mpr more⟩⟩

theorem resume_iff {m : Route} (valid : m.Allows n) :
    Flow.Runs machine (resume n (signals m.start n) claims m) reserved out.reports out.ledger ↔
      m.Finished n claims out := by
  cases m with
  | single =>
    change n = 1 at valid
    subst n
    exact direct_iff
  | all =>
    cases n with
    | zero => exact False.elim (valid.1 rfl)
    | succ _ => exact many_iff

end JsProof.JSCert.Registered.AsyncWaitDelivery

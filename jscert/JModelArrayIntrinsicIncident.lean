import JModelArrayIntrinsicOrigin
import JModelArrayIntrinsicDispatch

/-!
Invert a successful source assertion that requires the TypeError.
The handler was live at dispatch, its switch was enabled, and its
revoker ran. The ordinary target read still used the original proxy
as receiver. Brand classification then failed on that same heap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V flag)
open Test262.ObjectTag (World callback record link call)
open Test262.ObjectTag.TagFlow (Code Answer)
open Test262.ArrayIntrinsic (tagger)
open ArrayJoin (joinKey)
open Flow (Runs)
open Flow.Linear (machine)
variable {h t : World} {i handler f target : ObjectId} {k : Key} {r : Answer}

theorem marker (ran : Runs machine (enterTrap f handler target k (.object i)) h () t) :
    callback h f = some (.selfRevoke "revoke") := by
  rw [enterTrap,Flow.Runs.read_iff] at ran
  cases got : callback h f with
  | none => rw [got] at ran;cases ran
  | some cb =>
    rw [got] at ran
    cases cb with
    | selfRevoke name =>
      by_cases same : name = "revoke"
      · rw [same]
      · have ne : some (ObjectTag.Callback.selfRevoke name) ≠ some (.selfRevoke "revoke") :=
          fun eq => by cases eq; contradiction
        rw [enterTrap.match_1.eq_2 _ _ _ _ ne] at ran
        cases ran
    | _ => cases ran

theorem triggered (ran : Runs machine (enterTrap f handler target k (.object i)) h () t)
    (live : link h i = .live target handler) (dead : link t i = .revoked) :
    let next := record h (event f handler target k (.object i))
    ObjectTag.lookup next "revokeOnGet" = some (flag true) ∧
    ∃ fn, ObjectTag.lookup next "revoke" = some (.object fn) ∧
      callback next fn = some (.revoke i) ∧
      t = ObjectTag.revoke (record next (.callback fn .undef [])) i := by
  obtain ⟨_,b,eq,_,_,armed,off,on⟩ := ArrayIntrinsic.entered (marker ran) (enter_iff.mp ran)
  cases eq
  cases b with
  | false =>
    rw [off rfl] at dead
    cases live.symm.trans dead
  | true =>
    obtain ⟨fn,read,revoker,changed,_⟩ := ArrayIntrinsic.revoked (on rfl).1
    exact ⟨armed,fn,read,revoker,changed⟩

def Incident (h : World) (i : ObjectId) (t : World) :=
  ∃ target handler f u before o,
    link h i = .live target handler ∧ link h target = .ordinary ∧
    ObjectTag.trap h handler .read = (.normal (some f),u) ∧
    Runs machine (enterTrap f handler target joinKey (.object i)) u () before ∧
    (let next := record u (event f handler target joinKey (.object i))
     ObjectTag.lookup next "revokeOnGet" = some (flag true) ∧
     ∃ fn, ObjectTag.lookup next "revoke" = some (.object fn) ∧
       callback next fn = some (.revoke i) ∧
       before = ObjectTag.revoke (record next (.callback fn .undef [])) i) ∧
    link before i = .revoked ∧
    Get call before target joinKey (.object i) before.nodes.length (.normal .undef,t) ∧
    t.node target = some o ∧ Proxies.honorsRead .undef (o.own joinKey) = true ∧
    link t i = .revoked ∧
    Arrays.classify tagger.brands t (.object i) t.nodes.length = some .typeError

theorem incident (ran : Run (fallback i (.throws false)) h (r,t)) :
    r = .typeError ∧ Incident h i t := by
  obtain ⟨read,dead,classified,rejected⟩ := revoked ran
  obtain ⟨a,b,g,u,o,active,base,which,live,trap,node,valid⟩ := origin read dead
  obtain ⟨before,entered,get⟩ := forwarded.mp trap
  have already := ((frame get).2 i).symm.trans dead
  exact ⟨rejected,a,b,g,u,before,o,active,base,which,entered,
    triggered entered live already,already,get,node,valid,dead,classified⟩

end JsProof.JSCert.Registered.ArrayIntrinsicVM

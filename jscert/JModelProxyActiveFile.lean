import JModelSeries
import JModelProxyActiveWitness
import Test262ProxyForward

/-! A certificate contains the caller's argument-site proof, an
actual trap callback, its precise frame, the terminal state, and the
subsequent read of the result when the expression constructs. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyActive
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey)
open Objects.Proxies.Forward (Arguments listSite)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements fetch)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named Select Selects Caller)
open ProxyCaller (get get_eq)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (Memory trapId handlerId targetId resultId callId arrayProto links
  otherId outerId setup enabled unpackArgs beginCall selector)
open Test262.GeneratorMeta (num key)
open Test262.CallbackScripts (add)
variable {h u t : Memory} {src : Kind} {i : ObjectId} {v : V} {p : Script}

def observe (src : Kind) (v : V) : Flow.Linear.Code Memory V :=
  if src.build then match v with
    | .object id => get id (key "sum")
    | _ => .blocked "constructor failed to return object"
  else .done v

theorem observation {x} :
    Runs machine (observe src v) h x h ↔ Test262.ProxyForward.project src v h = some x := by
  unfold observe Test262.ProxyForward.project
  cases src.build with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),Runs.done_iff]
    exact ⟨fun a => congrArg some a.1,fun a => ⟨Option.some.inj a,rfl⟩⟩
  | true =>
    cases v with
    | object id =>
      rw [ite_eq_left rfl]
      exact ProxyCaller.get_iff.trans ⟨fun a => a.1,fun a => ⟨a,rfl⟩⟩
    | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

def Checked (p : Script) := Input p.source ∧ ∃ u v t,
  Path p.source u ∧ Delivery p.source u v t ∧
  Stage (execute p.source) (beginCall p.source) v t ∧
  Runs machine (observe p.source v) t p.expected t ∧
  t.extra.entered = true ∧ t.extra.calledTarget = false ∧
  (∀ n, p.count = some n → t.extra.count = num n) ∧
  (∀ saved, p.saved = some saved → t.extra.capture = saved)

theorem checked (p : Script) : Test262.ProxyForward.Passed p ↔ Checked p := by
  constructor
  · rintro ⟨sel,v,t,done,observed,fields⟩
    obtain ⟨u,route⟩ := (path p.source).mp sel
    have run := stage.mpr (runs_iff.mpr ((execute_eq p.source).trans done))
    exact ⟨prepared _,u,v,t,route,(delivered route).mp run,run,observation.mpr observed,fields⟩
  · rintro ⟨_,u,v,t,route,frame,_,seen,fields⟩
    have run := stage.mp ((delivered route).mpr frame)
    exact ⟨(path p.source).mpr ⟨u,route⟩,v,t,
      (execute_eq p.source).symm.trans (runs_iff.mp run),observation.mp seen,fields⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W}
    {src : String} {strict : Bool} :
    Test262.ProxyForward.Pass strict src ↔ Accepted sys first Test262.ProxyForward.lexAll
      Test262.ProxyForward.parse strict src Checked :=
  Series.file checked

end JsProof.JSCert.Registered.ProxyActive

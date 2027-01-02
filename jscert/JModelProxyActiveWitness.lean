import JModelProxyActiveConstruct

/-! The script's lookup and the subsequent execution are linked by
the same chosen endpoint and heap. The constructor path returns an
object. The apply path first retrieves the call method. -/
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
open Test262.ProxyForward (Selected)
open ProxyCaller (Applied Built)

def select (src : Kind) := named (S:=Record) (if src.build then "construct" else "apply")

def Path (src : Kind) (h : Memory) :=
  Stage (ProxyTransit.route links (select src) 3 src.proxy)
    (beginCall src) (.trap trapId handlerId targetId) h

theorem path (src : Kind) : Selected src ↔ ∃ h, Path src h := by
  have ok : Selects (select src) (selector src) := by
    unfold select selector
    cases src.build <;> exact ProxyTransit.names _
  constructor
  · rintro ⟨cost,u,le,seen,_⟩
    exact ⟨u,stage.mpr ((ProxyTransit.arrives ok).mpr ⟨cost,le,seen⟩)⟩
  · rintro ⟨u,run⟩
    obtain ⟨cost,le,seen⟩ := (ProxyTransit.arrives ok).mp (stage.mp run)
    exact ⟨cost,u,le,seen,Objects.Proxies.Forward.arguments _ _ _ (small src)⟩

theorem call_iff (src : Kind) :
    Stage (method src) (beginCall src) v t ↔
      Runs machine (get src.proxy (key "call")) (beginCall src) (.object callId) (beginCall src) ∧
      Stage (invoke src) (beginCall src) v t := by
  rw [stage,method,Runs.bind_iff]
  constructor
  · rintro ⟨f,w,seen,done⟩
    cases ProxyCaller.preserved seen
    by_cases eq : f = .object callId
    · rw [ite_eq_left eq] at done
      exact ⟨eq ▸ seen,stage.mpr done⟩
    · rw [ite_eq_right eq] at done; cases done
  · rintro ⟨seen,done⟩
    refine ⟨_,_,seen,?_⟩
    rw [ite_eq_left rfl]
    exact stage.mp done

theorem build_iff (src : Kind) (nt : ObjectId) :
    Stage (build src nt) (beginCall src) v t ↔
      ∃ j, v = .object j ∧ Stage (create src nt) (beginCall src) j t := by
  rw [stage,build,next,Runs.bind_iff]
  constructor
  · rintro ⟨c,w,hit,last⟩
    cases c with
    | normal j => cases last; exact ⟨j,rfl,stage.mpr hit⟩
    | _ => cases last
  · rintro ⟨j,rfl,seen⟩
    exact ⟨_,_,stage.mp seen,.done⟩

def Delivery (src : Kind) (u : Memory) (v : V) (t : Memory) :=
  if src.build then ∃ j, v = .object j ∧
    Built (config src) (trap src) trapId handlerId targetId
      (if src.nested then otherId else src.proxy) src.args u j t
  else
    Runs machine (get src.proxy (key "call")) (beginCall src) (.object callId) (beginCall src) ∧
    Applied (config src) (trap src) trapId handlerId targetId src.subject src.args u v t

theorem delivered (hit : Path src u) :
    Stage (execute src) (beginCall src) v t ↔ Delivery src u v t := by
  unfold execute Delivery
  have entered := stage.mp hit
  unfold select at entered
  cases yes : src.build <;> rw [yes] at entered
  · rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true),call_iff]
    exact and_congr_right fun _ => ProxyCaller.applied (m:=config src) (sel:=named "apply") entered
  · rw [ite_eq_left rfl,ite_eq_left rfl,build_iff]
    exact exists_congr fun _ => and_congr_right fun _ =>
      ProxyCaller.built (m:=config src) (sel:=named "construct") entered

end JsProof.JSCert.Registered.ProxyActive

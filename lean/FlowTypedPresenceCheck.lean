import FlowClassProxyGet
import FlowClassOrdinaryLookup
import ObjectProxyHas

/-! Ordinary presence uses bounded prototype search. A false proxy
report inspects the target after the trap. A truthy report returns
immediately without reading the target's descriptor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ProxyPresence
open Objects (Heap ObjectId Key)
open Objects.Proxies (honorsOwn)
open Objects.Proxies.Presence (Hooks keyValue)
open ObjectEffect (Code chain next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

def ordinary (id : ObjectId) (key : Key) : Code S Q R Bool :=
  .read fun h => (OrdinaryAccess.lookup id key h.nodes.length).bind fun found =>
    .done (.normal found.isSome)

theorem ordinary_iff (id key) :
    Implements sys (ordinary id key) (fun h => Objects.Proxies.Presence.direct h id key) := by
  intro h out t
  rw [ordinary,Runs.read_iff]
  dsimp only
  rw [Runs.bind_iff,Objects.Proxies.Presence.direct]
  constructor
  · rintro ⟨found,u,read,done⟩
    cases done
    have lookup := (OrdinaryAccess.lookup_iff id key h.nodes.length).mp read
    dsimp only at lookup
    cases step : Objects.search h id key h.nodes.length with
    | none => rw [step] at lookup; cases lookup
    | some d => rw [step] at lookup; cases lookup; rfl
  · intro hit
    cases step : Objects.search h id key h.nodes.length with
    | none => rw [step] at hit; cases hit
    | some d =>
      rw [step] at hit
      cases hit
      exact ⟨_,_,(OrdinaryAccess.lookup_iff id key h.nodes.length).mpr
        (by dsimp only; rw [step]; rfl),.done⟩

def settle (target : ObjectId) (key : Key) (v : Objects.Value) : Code S Q R Bool :=
  if Objects.Properties.truthy v then .done (.normal true)
  else ProxyEffect.check target (fun o _ => honorsOwn o key none) false

theorem settle_iff (target key v) :
    Implements sys (settle target key v) (Objects.Proxies.Presence.settle target key v) := by
  intro h out t
  rw [settle,Objects.Proxies.Presence.settle]
  split
  · exact Implements.done _
  · exact ProxyEffect.check_iff target (fun o _ => honorsOwn o key none) false

end JsProof.Flow.ProxyPresence

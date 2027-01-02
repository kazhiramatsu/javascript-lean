import FlowTypedPresenceSelect

/-! Exact domain of comparison with Flow.Proxy.has. Neither nested
targets nor the extra language-machine metadata are identified with
the ordinary Test262 heap. Getter and callback assumptions concern
only the calls reached at the selected input. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PresenceBridge
open Objects (Outcome Object)
open Objects.Proxies.Presence (Hooks keyValue)
open Proxy (Agrees Target links lift)
variable {s t : World} {m : Module} {sys : Machine} {k : Key}
  {i handler target fn : Nat} {hooks : Hooks Slots} {v : Val}
open Objects.Proxies.Presence (Executed)

def Compatible (sys : Machine) (m : Module) (hooks : Hooks Slots) (s : World)
    (i : Nat) (k : Key) :=
  hooks.link s.heap i = links s.heap i ∧
    match links s.heap i with
    | .ordinary => Physical m s.heap i k
    | .revoked => True
    | .live target handler =>
      hooks.link s.heap target = .ordinary ∧ Selected sys m hooks s i handler target k

theorem agrees (ok : Compatible sys m hooks s i k) :
    Agrees sys (Proxy.has m i k) s (rendered (Objects.Proxies.Presence.run hooks s.heap i k)) := by
  obtain ⟨eq,branches⟩ := ok
  rw [Objects.Proxies.Presence.run,eq]
  cases link : links s.heap i <;> rw [link] at branches
  · apply forwarded (target:=i) (post:=s.heap) _ branches
    rw [Proxy.route,Runs.read_iff,link]
    exact .done
  · change Runs sys (Proxy.has m i k) s (.error .typeError) s
    rw [Proxy.has,Proxy.through]
    apply Runs.aborted
    rw [Proxy.route,Runs.read_iff,link]
    exact .done
  · rename_i target handler
    obtain ⟨ordinary,active⟩ := branches
    dsimp only
    rw [ite_eq_left ordinary]
    exact selected link active

theorem language_iff (ok : Compatible sys m hooks s i k) {out : Exit Val} :
    Runs sys (Proxy.has m i k) s out t ↔
      ∃ answer h, Executed hooks s.heap i k (answer,h) ∧
        out = lift (answer.map flag) ∧ t = {s with heap:=h} := by
  rw [(agrees ok).iff]
  constructor
  · rintro ⟨a,h,step,r,t⟩
    obtain ⟨⟨c,u⟩,ran,result⟩ := Objects.Assign.map_some step
    cases result
    exact ⟨c,u,Objects.Proxies.Presence.run_iff.mp ran,r,t⟩
  · rintro ⟨a,h,ran,rfl,rfl⟩
    refine ⟨_,_,?_,rfl,rfl⟩
    rw [rendered,Objects.Proxies.Presence.run_iff.mpr ran]
    rfl

theorem vm_iff {Q R : Type} {m' : ProxyPresence.Methods Slots Q R}
    {e : Expansion Heap Q R} {out : Exit Val}
    (ok : Compatible sys m hooks s i k) (mapping : ProxyPresence.Models (plain e) m' hooks) :
    Runs sys (Proxy.has m i k) s out t ↔
      ∃ answer h, VM.Trace e (VM.start (ProxyPresence.dispatch hooks m' i k) s.heap)
        (VM.start (.done answer) h) ∧ out = lift (answer.map flag) ∧ t = {s with heap:=h} := by
  rw [language_iff ok]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (ProxyPresence.trace_iff mapping).symm Iff.rfl

end JsProof.Flow.PresenceBridge

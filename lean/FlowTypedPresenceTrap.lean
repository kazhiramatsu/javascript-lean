import FlowTypedPresenceDirect
import FlowTypedPresenceHide

/-! A method getter can replace the heap before the callback. The
captured target and handler stay fixed, while the callback determines
the heap used by the invariant check. -/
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
open Objects.Proxies.Presence (route settle)

def hookCall (hooks : Hooks Slots) (post : Heap) (fn handler target : Nat) (k : Key) :=
  hooks.call post fn (.object handler) [.object target,keyValue k]

def Captured (sys : Machine) (m : Module) (hooks : Hooks Slots) (s : World)
    (fn handler target : Nat) (k : Key) :=
  let q := hookCall hooks s.heap fn handler target k
  Agrees sys (Proxy.trap fn handler target [Flow.keyValue k]) s q ∧
  ∀ v h, q = some (.normal v,h) → truth v = false → ∃ o, Target m h target o

theorem trapped {post : Heap} (path : Runs sys (Proxy.route m (key "has") (i+1) i) s
    (.ok (.trap fn handler target)) {s with heap:=post})
    (call : Captured sys m hooks {s with heap:=post} fn handler target k) :
    Agrees sys (Proxy.has m i k) s (rendered (route hooks target handler k (some fn) post)) := by
  rw [Proxy.has,Proxy.through]
  refine through_result path rfl ?_
  exact chained (resume:=settle target k) call.1 fun v h ret =>
    finish_agrees (call.2 v h ret)

end JsProof.Flow.PresenceBridge

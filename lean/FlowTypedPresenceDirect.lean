import FlowTypedPresenceResult

/-! Ordinary lookup agrees when all visible properties of this key
are in the physical heap. Exclude inherited proxy barriers and hidden
function metadata. The intrinsic-root check is needed only on a miss. -/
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
open Objects.Proxies.Presence (direct)
open Proxy (hasDirect barrier)

structure Physical (m : Module) (h : Heap) (i : Nat) (k : Key) : Prop where
  clear : barrier h i k = none
  visible : ((Module.callableIn m h i).isSome && Act.hiddenFunctionKey h i k) = false
  root : Objects.search h i k h.nodes.length = some none →
    Act.fromRoot m h i k = some false

theorem direct_agrees (ok : Physical m s.heap i k) :
    Agrees sys (hasDirect m k i) s (rendered (direct s.heap i k)) := by
  rw [hasDirect]
  apply Agrees.read
  rw [ok.clear,ok.visible,direct]
  cases found : Objects.search s.heap i k s.heap.nodes.length with
  | none => exact Agrees.stops _
  | some hit =>
    cases hit with
    | some => exact Runs.done
    | none =>
      dsimp only [Bool.false_eq_true,ite_false]
      rw [ok.root found]
      exact Runs.done

theorem forwarded {post : Heap} (route : Runs sys (Proxy.route m (key "has") (i+1) i) s
    (.ok (.ordinary target)) {s with heap:=post}) (ok : Physical m post target k) :
    Agrees sys (Proxy.has m i k) s (rendered (direct post target k)) := by
  rw [Proxy.has,Proxy.through]
  exact through_result route rfl (direct_agrees ok)

end JsProof.Flow.PresenceBridge

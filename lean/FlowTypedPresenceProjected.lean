import FlowTypedPresenceLanguage
import FlowLinear

/-! Construct the projected plan directly from a handler Methods table
and an invocation handler. Each is a separate effect. The full machine
part permits arbitrary inlined methods and ordinary call requests. -/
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

def adapters (hooks : Hooks Slots) : ProxyPresence.Methods Slots Empty Empty where
  find j := .action (fun h => hooks.method h j) "unsupported has method access"
  call f recv args := .action (fun h => hooks.call h f recv args) "unsupported has callback"

theorem models (hooks : Hooks Slots) : ProxyPresence.Models Linear.machine (adapters hooks) hooks :=
  ⟨fun _ => Effect.Implements.action _ _,fun _ _ _ => Effect.Implements.action _ _⟩

theorem vm_trace_iff {e : Expansion World Request Reply} {out : Exit Val}
    (ok : Compatible (plain e) m hooks s i k) :
    VM.Trace e (VM.start (Proxy.has m i k) s) (VM.start (.done out) t) ↔
      ∃ answer h, VM.Trace Linear.expansion
        (VM.start (ProxyPresence.dispatch hooks (adapters hooks) i k) s.heap)
        (VM.start (.done answer) h) ∧ out = lift (answer.map flag) ∧ t = {s with heap:=h} :=
  VM.execution_iff.trans (vm_iff ok (models hooks))

def surface (m : Module) (get : Proxy.Get)
    (call : Heap → Nat → Val → List Val → Option (Outcome Slots Val)) : Hooks Slots :=
  ⟨links,Proxy.select m get (key "has"),call⟩

theorem live {get : Proxy.Get} {call : Heap → Nat → Val → List Val → Option (Outcome Slots Val)}
    (proxy : links s.heap i = .live target handler)
    (ordinary : links s.heap target = .ordinary)
    (read : Agrees sys (Act.readAt m handler (key "has")) s (get s.heap handler (key "has")))
    (rest : ∀ choice h, Proxy.select m get (key "has") s.heap handler = some (.normal choice,h) →
      Continuation sys m (surface m get call) {s with heap:=h} i handler target k choice) :
    Compatible sys m (surface m get call) s i k := by
  refine ⟨rfl,?_⟩
  rw [proxy]
  exact ⟨ordinary,Proxy.method_agrees read,rest⟩

theorem revoked (whereAt : hooks.link s.heap i = links s.heap i)
    (dead : Proxy.link s.heap i = .revoked) :
    Compatible sys m hooks s i k := by
  refine ⟨whereAt,?_⟩
  rw [links,dead]
  trivial

theorem after_clear {pair : Proxy.Pair} (get call)
    (present : Proxy.link s.heap i = .live pair) :
    Runs sys (Proxy.has m i k) {s with heap:=Proxy.clear s.heap i} (.error .typeError)
      {s with heap:=Proxy.clear s.heap i} ∧
    Objects.Proxies.Presence.Executed (surface m get call) (Proxy.clear s.heap i) i k
      (.typeError,Proxy.clear s.heap i) := by
  let u := {s with heap:=Proxy.clear s.heap i}
  have dead : Proxy.link u.heap i = .revoked := (Proxy.Revoke.cleared present).1
  have ok : Compatible sys m (surface m get call) u i k := revoked rfl dead
  have done : Objects.Proxies.Presence.Executed (surface m get call) u.heap i k
      (.typeError,u.heap) := by
    unfold Objects.Proxies.Presence.Executed
    dsimp only [surface]
    rw [links,dead]
  exact ⟨(language_iff ok).mpr ⟨_,_,done,rfl,rfl⟩,done⟩

end JsProof.Flow.PresenceBridge

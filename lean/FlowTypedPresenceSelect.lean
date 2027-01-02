import FlowTypedPresenceTrap

/-! The one-proxy fragment permits a handler lookup that revokes the
original proxy. Only a missing trap needs a fresh ordinary endpoint
and a remaining link in the route budget. -/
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

def Continuation (sys : Machine) (m : Module) (hooks : Hooks Slots) (s : World)
    (i handler target : Nat) (k : Key) : Option Nat → Prop
  | none => i ≠ 0 ∧ Proxy.link s.heap target = .ordinary ∧ Physical m s.heap target k
  | some id => Captured sys m hooks s id handler target k

def Selected (sys : Machine) (m : Module) (hooks : Hooks Slots) (s : World)
    (i handler target : Nat) (k : Key) :=
  let method := hooks.method s.heap handler
  Agrees sys (Proxy.method m handler (key "has")) s method ∧
  ∀ choice h, method = some (.normal choice,h) →
    Continuation sys m hooks {s with heap:=h} i handler target k choice

theorem unavailable
    (live : links s.heap i = .live target handler)
    (no : Agrees sys (Proxy.method m handler (key "has")) s none) :
    Agrees sys (Proxy.has m i k) s none := by
  intro out u act
  rw [Proxy.has,Proxy.through] at act
  obtain ⟨_,_,path,_⟩ := Runs.bind_iff.mp act
  rw [Proxy.route,Runs.read_iff,live] at path
  obtain ⟨_,_,read,_⟩ := Runs.bind_iff.mp path
  exact no _ _ read

theorem interrupted {err : Abrupt}
    (live : links s.heap i = .live target handler)
    (stop : Runs sys (Proxy.method m handler (key "has")) s (.error err) t) :
    Runs sys (Proxy.has m i k) s (.error err) t := by
  rw [Proxy.has,Proxy.through]
  apply Runs.aborted
  rw [Proxy.route,Runs.read_iff,live]
  exact Runs.aborted stop

theorem selected (live : links s.heap i = .live target handler)
    (ok : Selected sys m hooks s i handler target k) :
    Agrees sys (Proxy.has m i k) s (rendered (Outcome.after (hooks.method s.heap handler)
      (Objects.Proxies.Presence.route hooks target handler k))) := by
  obtain ⟨method,rest⟩ := ok
  cases result : hooks.method s.heap handler with
  | none =>
    rw [result] at method
    exact unavailable live method
  | some pair =>
    obtain ⟨c,h⟩ := pair
    rw [result] at method
    change Runs sys _ _ (lift c) {s with heap:=h} at method
    cases c with
    | typeError => exact interrupted live method
    | throwValue v => exact interrupted live method
    | normal choice =>
      have next := rest choice h result
      cases choice with
      | none =>
        obtain ⟨positive,plain,visible⟩ := next
        apply forwarded (post:=h) (target:=target) _ visible
        rw [Proxy.route,Runs.read_iff,live]
        apply Runs.thenDo method
        cases i with
        | zero => exact False.elim (positive rfl)
        | succ fuel => exact Proxy.ordinary_route_run plain fuel
      | some id =>
        apply trapped (post:=h) (handler:=handler) (target:=target) (fn:=id) _ next
        rw [Proxy.route,Runs.read_iff,live]
        exact method.thenDo .done

end JsProof.Flow.PresenceBridge

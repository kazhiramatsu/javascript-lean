import FlowProxyRoute
import FlowEffects

/-!
A concrete way to supply handler reads to the proxy bridge. Ordinary
data and absent properties need no callback assumption. A getter needs
only the call it performs with the original handler as receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Descriptor Search Calls Found)
open Objects.Proxies.Forward (Endpoint Reaches ordinaryLookup)

def handlerRead (call : Calls Slots) : Get :=
  fun h i k => Objects.get call h i k (.object i) h.nodes.length

def Getter (sys : Machine) (s : World) (call : Calls Slots) (i : Nat) : Descriptor → Prop
  | .accessor (some g) .. =>
    Agrees sys (.send (.invoke g (.object i) [])) s (some (call g (.object i) [] s.heap))
  | _ => True

variable {sys : Machine} {m : Module} {s t : World} {i j f : Nat}
  {k : Key} {call : Calls Slots} {d : Descriptor}

theorem read_handler (ordinary : Module.callableIn m s.heap i = none)
    (regular : barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,d⟩))
    (callback : Getter sys s call i d) :
    Agrees sys (Act.readAt m i k) s (handlerRead call s.heap i k) := by
  rw [handlerRead,Objects.get,path.run]
  cases d with
  | data => exact Runs.readFound ordinary regular path .done
  | accessor getter setter e c =>
    cases getter with
    | none => exact Runs.readFound ordinary regular path .done
    | some g =>
      change Agrees sys (Act.readAt m i k) s (some (call g (.object i) [] s.heap))
      change Agrees sys (.send (.invoke g (.object i) [])) s
        (some (call g (.object i) [] s.heap)) at callback
      generalize call g (.object i) [] s.heap = effect at callback ⊢
      obtain ⟨r,h⟩ := effect
      exact Runs.readFound ordinary regular path callback

theorem missing_handler (ordinary : Module.callableIn m s.heap i = none)
    (regular : barrier s.heap i k = none)
    (absent : Search s.heap i k s.heap.nodes.length none)
    (visible : Act.fromRoot m s.heap i k = some false) :
    Agrees sys (Act.readAt m i k) s (handlerRead call s.heap i k) := by
  rw [handlerRead,Objects.get,absent.run]
  change Runs sys (Act.readAt m i k) s (.ok .undef) s
  rw [Act.readAt,Runs.read_iff,simple_read regular,ordinary,absent.run]
  change Runs sys (Act.readMissing m s i k) s _ _
  rw [Act.readMissing,visible]
  exact .done

theorem ordinary_route {n : Nat} {out : Exit Endpoint}
    (inputs : Aligned sys m (handlerRead call) k n s i) :
    Runs sys (route m k n i) s out t ↔
      ∃ a h cost, cost ≤ n ∧
        Reaches links (ordinaryLookup call (enabled m) k) s.heap i cost (a,h) ∧
        out = lift a ∧ t = {s with heap := h} := route_iff inputs

/-- A data method provides a one-step route for every larger budget,
without an assumption about calling the method. -/
theorem selected {handler target : Nat} {w e c : Bool} {n : Nat}
    (live : link s.heap i = .live ⟨target,handler⟩)
    (ordinary : Module.callableIn m s.heap handler = none)
    (regular : barrier s.heap handler k = none)
    (path : Search s.heap handler k s.heap.nodes.length (some ⟨j,.data (.object f) w e c⟩))
    (callable : enabled m s.heap f = true) :
    Runs sys (route m k (n+1) i) s (.ok (.trap f handler target)) s := by
  rw [route,Runs.read_iff,links,live]
  have selectedMethod : Runs sys (method m handler k) s (.ok (some f)) s := by
    unfold method
    apply (Runs.readFound ordinary regular path Runs.done).thenDo
    rw [Runs.read_iff,Objects.Proxies.Forward.methodValue,ite_eq_left callable]
    exact .done
  exact selectedMethod.thenDo .done

end JsProof.Flow.Proxy

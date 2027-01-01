import FlowClassProxyGet
import FlowClassOrdinaryGet
import ObjectTagProxy

/-! Compose two independent dispatchers for ordinary accessors and
    [[Get]] traps. Both receive the original receiver. Revalidate
    the target's data descriptor in the trap's return world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyEffect
open Objects (ObjectId Key Heap)
open Objects.Proxies (Hooks Link honorsRead)
open ObjectEffect (Code)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Reader (S Q R : Type) where
  lookup : ObjectId → Code S Q R (Option ObjectId)
  trap : ObjectId → ObjectId → ObjectId → Key → Objects.Value → Code S Q R Objects.Value
  fire : OrdinaryAccess.Dispatcher S Q R

structure Models (sys : System (Heap S) Q R) (m : Reader S Q R)
    (ops : Hooks S) (call : Objects.Calls S) : Prop where
  lookup : ∀ i, Implements sys (m.lookup i) (fun h => some (ops.lookup h i .read))
  trap : ∀ f id target k receiver, Implements sys (m.trap f id target k receiver)
    (fun h => some (ops.read h f id target k receiver))
  fire : OrdinaryAccess.Dispatches sys m.fire call

variable {m : Reader S Q R} {ops : Hooks S} {call : Objects.Calls S}

def Reader.direct (m : Reader S Q R) (k : Key) (recv : Objects.Value) (base : ObjectId) :
    Code S Q R Objects.Value :=
  .read fun h => OrdinaryAccess.get m.fire base k recv h.nodes.length

theorem direct_iff (ok : Models sys m ops call) (k recv base) :
    Implements sys (m.direct k recv base) (fun h => Objects.get call h base k recv h.nodes.length) :=
  fun {h _ _} => Runs.read_iff.trans (OrdinaryAccess.get_iff ok.fire base k recv h.nodes.length)

def Reader.single (m : Reader S Q R) (link : Heap S → ObjectId → Link)
    (k : Key) (recv : Objects.Value) (base : ObjectId) : Code S Q R Objects.Value :=
  dispatch link base m.lookup (m.direct k recv)
    (fun f id target => validate target (m.trap f id target k recv)
      (fun o v => honorsRead v (o.own k)))

theorem single_iff (ok : Models sys m ops call) (k recv base) :
    Implements sys (m.single ops.link k recv base)
      (fun h => Objects.Proxies.get ops call h base k recv) :=
  dispatch_iff ops .read base
    (ordinary := fun h i => Objects.get call h i k recv h.nodes.length)
    (trapped := fun h f id target =>
      Objects.Proxies.validate target (ops.read h f id target k recv)
        (fun o v => honorsRead v (o.own k)))
    ok.lookup (direct_iff ok k recv)
    (fun f id target => validate_iff target _ (ok.trap f id target k recv))

end JsProof.Flow.ProxyEffect

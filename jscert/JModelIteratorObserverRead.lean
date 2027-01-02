import JModelIteratorObserverCall

/-!
The get trap appends the key before calling Reflect.get on the target with the original receiver. Invalid paths use the profile's explicit invalid state and are excluded by subsequent guards.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ProxyObserver
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag ascii)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg func returnFn)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assignment.Closing (returnKey)
open IteratorObserver (Setup ops proxy)

def reflect (c : Subject) (k : Key) (receiver : V) : Action :=
  (event c.log "get" c.setup.readName k).bind fun _ =>
    (IteratorConversion.get (ops c) c.target k receiver).bind fun
      | .normal v => insist (IteratorObserver.accepted v) (.done (.normal v))
      | _ => .blocked "unexpected abrupt target read"

theorem reflect_eq (c : Subject) (k : Key) (receiver : V) (h : Memory) :
    effect (reflect c k receiver) h = IteratorObserver.reflect c h k receiver := by
  rw [reflect,Flow.Linear.resume,event_eq,IteratorObserver.reflect]
  apply continue_eq
  intro t
  rw [sequence,IteratorConversion.get_eq]
  apply continue_eq
  rintro ⟨r,z⟩
  cases r with
  | normal v =>
    dsimp only
    rw [Flow.Linear.test]
    rfl
  | _ => rfl

theorem reflected {c : Subject} {k : Key} {receiver v : V} {h z : Memory}
    (ran : Ends (reflect c k receiver) h (.normal v) z) :
    ∃ t, Ends (event c.log "get" c.setup.readName k) h () t ∧
      Get (ops c).call t c.target k receiver t.nodes.length (.normal v,z) ∧
      IteratorObserver.accepted v = true := by
  rw [relation,Flow.Linear.runs_iff,reflect_eq] at ran
  obtain ⟨t,log',next⟩ := IteratorObserver.reflected ran
  refine ⟨t,?_,next⟩
  rw [relation,store_iff,event_eq]
  exact log'

def trap (c : Subject) : IteratorProxy.Trap Cell :=
  fun f receiver target k self =>
    if f = c.trap ∧ receiver = c.handler ∧ target = c.target ∧ self = .object c.proxy then
      complete (reflect c k self)
    else emit IteratorTrace.stuck

theorem models (c : Subject) : IteratorProxy.Models (proxy c) (trap c) := by
  intro f receiver target k self h
  dsimp only [trap,proxy]
  by_cases matched : f = c.trap ∧ receiver = c.handler ∧ target = c.target ∧ self = .object c.proxy
  · rw [ite_eq_left matched,ite_eq_left matched,complete_eq,reflect_eq]
  · rw [ite_eq_right matched,ite_eq_right matched,emit_effect]

theorem checked_read {c : Subject} {k : Key} {v : V} {h z : Memory} {o : Object}
    (distinct : c.target ≠ c.proxy)
    (handler : staticRead h c.handler (key "get") = some (.object c.trap))
    (ran : Ends (reflect c k (.object c.proxy)) h (.normal v) z) (node : z.node c.target = some o) :
    effect (IteratorProxy.proxyGet (proxy c) (trap c) (ops c).call c.proxy k (.object c.proxy)) h =
    some (if Proxies.honorsRead v (o.own k) then (.normal v,z) else (.typeError,z)) := by
  rw [relation,Flow.Linear.runs_iff,reflect_eq] at ran
  rw [IteratorProxy.get_eq (models c)]
  rw [IteratorObserver.afterTrap distinct handler ran node]
  cases Proxies.honorsRead v (o.own k) <;> rfl

end JsProof.JSCert.Registered.ProxyObserver

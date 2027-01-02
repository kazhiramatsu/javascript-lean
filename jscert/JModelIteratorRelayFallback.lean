import JModelIteratorRelayRead

/-!
An absent own property trap leaves the dummy target as the source of the descriptor. A cyclic target cannot take this path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorForwarding
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph)
open IteratorInputs (hooks)
open IteratorShape (ordinaryFunction fromId)
open IteratorProxy (Trap Models)
open IteratorRelay (Mode)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.From (Handle)
open Iteration.Helper (Request)
open IteratorFrom (cfg)
variable {c : Observer} {g : Graph} {s : IteratorRelay.State} {mode : Mode}
  {w : Handle} {p : IteratorRelay.Program} {fixed : Bool} {q : Request} {qs : List Request}
open IteratorRelay (absent)

def inspect (c : Observer) (k : Key) (v : V) : Action :=
  .read fun h => insist (absent h c "getOwnPropertyDescriptor") <|
    if c.dummy = c.outer then .blocked "cyclic proxy target"
    else Flow.ProxyEffect.check c.dummy (fun o x => Proxies.honorsRead x (o.own k)) v

theorem no_handler (ran : Ends (inspect c k v) h answer.1 answer.2) :
    IteratorApply.Read hooks.call h c.handler (key "getOwnPropertyDescriptor") .undef := by
  rw [inspect,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked] at ran
  exact IteratorApply.read_iff.mpr (IteratorRelay.no_trap ran.1)

theorem inspect_eq (c : Observer) (k : Key) (v : V) (h : Memory) :
    effect (inspect c k v) h = IteratorRelay.invariant c h k v := by
  rw [inspect,effect,IteratorRelay.invariant]
  cases absent h c "getOwnPropertyDescriptor" with
  | false => rfl
  | true =>
    dsimp only [Flow.Linear.insist,Proxies.own,Proxies.dispatch,IteratorTrap.link]
    rw [ite_eq_left (show c.outer = c.outer from rfl)]
    by_cases same : c.dummy = c.outer
    · rw [ite_eq_left same]
      dsimp only
      rw [ite_eq_left same]
      rfl
    · rw [ite_eq_right same]
      dsimp only
      rw [ite_eq_right same]
      rw [ite_eq_left (show true = true from rfl)]
      rw [Flow.Linear.effect_of_implements (Flow.ProxyEffect.check_iff c.dummy
        (fun o x => Proxies.honorsRead x (o.own k)) v) h]
      change _ = (do
        let (.normal desc,t) ← (h.node c.dummy).map
          (fun (o : Objects.Object) => (Objects.Completion.normal (o.own k), h)) | none
        Proxies.checked (Proxies.honorsRead v desc) t v)
      cases h.node c.dummy <;> rfl

end JsProof.JSCert.Registered.IteratorForwarding

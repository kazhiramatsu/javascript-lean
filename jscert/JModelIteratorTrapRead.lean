import JModelIteratorLogRecord
import JModelIteratorProxyGet

/-!
Expose both the effectful handler method lookup and the trap as VM plans. Recheck target invariants only after the trap returns.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrapVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph getKey bad route link label)
open IteratorInputs (context hooks)
open IteratorShape (ordinaryFunction)
open IteratorProxy (Trap Models)
variable {c : Observer} {g : Graph} {m : Method} {d : Values.Datum}
  {p : IteratorTrap.Program} {fixed : Bool} {call : Calls Cell}
abbrev Selection := Code Memory (Objects.Completion (Option ObjectId))
abbrev Lookup := ObjectId → Selection
abbrev Get := Code Memory (Objects.Completion V)

def Selects (px : Proxies.Hooks Cell) (pick : Lookup) :=
  ∀ id h, effect (pick id) h = some (px.lookup h id .read)

def request (px : Proxies.Hooks Cell) (pick : Lookup) (trap : Trap Cell)
    (call : Calls Cell) (i : ObjectId) (k : Key) (self : V) : Get :=
  Flow.ProxyEffect.get px.link i pick trap call k self

theorem request_eq {px : Proxies.Hooks Cell} {pick : Lookup} {trap : Trap Cell}
    (select : Selects px pick) (model : Models px trap) (call : Calls Cell) (i : ObjectId)
    (k : Key) (self : V) (h : Memory) :
    effect (request px pick trap call i k self) h = Proxies.get px call h i k self := by
  apply Flow.Linear.effect_of_implements
  apply Flow.ProxyEffect.get_iff
  · intro id s r t
    rw [Flow.Linear.runs_iff,select]
  · intro f receiver target name x s r t
    rw [Flow.Linear.runs_iff,model]

theorem equivalent {px : Proxies.Hooks Cell} {pick : Lookup} {trap : Trap Cell}
    (select : Selects px pick) (model : Models px trap) {result : Objects.Completion V} :
    Ends (request px pick trap call i k self) h result t ↔
      Ends (IteratorProxy.proxyGet px trap call i k self) h result t := by
  rw [relation,Flow.Linear.runs_iff,request_eq select model,
    relation,Flow.Linear.runs_iff,IteratorProxy.get_eq model]

end JsProof.JSCert.Registered.IteratorTrapVM

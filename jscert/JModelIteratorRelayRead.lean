import JModelIteratorRelayClosure

/-!
Run the outer read and the nested read with separate receivers. Both perform the proxy lookup and validate the target after the trap.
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
open IteratorTrapVM (request request_eq lookup select choose choose_iff factory models reflect reflect_eq)
open Flow.Linear (onBlocked resume_effect)

def proxy (s : IteratorRelay.State) : Proxies.Hooks Cell :=
  {IteratorTrap.proxy s.graph with read := IteratorRelay.trap s}

def trap (s : IteratorRelay.State) : Trap Cell := fun fn handler target k receiver =>
  onBlocked ((reflect s.graph fn handler target k receiver).bind (capture s k))
    (emit IteratorTrace.stuck)

theorem trapped (s : IteratorRelay.State) : Models (proxy s) (trap s) := by
  intro fn handler target k self h
  change _ = some (IteratorRelay.trap s h fn handler target k self)
  rw [trap,onBlocked,effect,resume_effect,sequence,reflect_eq,IteratorRelay.trap]
  cases IteratorTrap.reflect s.graph h fn handler target k self with
  | none => rfl
  | some pair =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [capture_eq]
    cases IteratorRelay.bindResult s k pair <;> rfl

def outer (s : IteratorRelay.State) (k : Key) : Action :=
  request (proxy s) (IteratorTrapVM.lookup s.graph.relay .read) (trap s) hooks.call s.graph.proxy k
    (.object s.graph.proxy)

theorem outer_eq (s : IteratorRelay.State) (k : Key) (h : Memory) :
    effect (outer s k) h = IteratorRelay.outer s h k :=
  request_eq (px := proxy s) (select s.graph) (trapped s) _ _ _ _ _

def redirect (c : Observer) (i : ObjectId) : Proxies.Hooks Cell :=
  {IteratorTrap.inner c with read := IteratorTrap.factory {c with outer := i}}

def readTarget (c : Observer) (i : ObjectId) (k : Key) : Action :=
  request (redirect c i) (choose c) (factory {c with outer := i}) hooks.call c.outer k (.object i)

theorem readTarget_eq (c : Observer) (i : ObjectId) (k : Key) (h : Memory) :
    effect (readTarget c i k) h = IteratorRelay.readTarget c h i k :=
  request_eq (px := redirect c i) (choose_iff c) (models {c with outer := i}) _ _ _ _ _

end JsProof.JSCert.Registered.IteratorForwarding

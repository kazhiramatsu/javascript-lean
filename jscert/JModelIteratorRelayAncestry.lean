import JModelIteratorRelayNested
import FlowClassPrototypeWalk

/-!
Prototype dispatch records getPrototypeOf before checking the ordinary fallback. Walk the actual prototype chain of the resolved base.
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
open IteratorAuditLog (record record_eq)
open IteratorRelay (probe ordinary)
open Flow.PrototypeGraph (walk walk_iff)

def lineage (s : IteratorRelay.State) (id p : ObjectId) : Code Memory Bool :=
  .read fun h => fetch (ordinary s h id) fun base => fetch (h.node base) fun o =>
    insist o.extensible <| walk p o.prototype h.nodes.length

theorem lineage_eq (s : IteratorRelay.State) (id p : ObjectId) (h : Memory) :
    effect (lineage s id p) h = (do
      let base ← ordinary s h id
      let o ← h.node base
      guard o.extensible
      let b ← Prototypes.walk h p o.prototype h.nodes.length
      return (b,h)) := by
  rw [lineage,effect,Flow.Linear.lookup]
  apply continue_eq
  intro base
  rw [Flow.Linear.lookup]
  apply continue_eq
  intro o
  rw [Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [Flow.Linear.effect_of_implements (walk_iff ..) h]
  cases Prototypes.walk h p o.prototype h.nodes.length <;> rfl

def inherits (s : IteratorRelay.State) (i p : ObjectId) : Code Memory Bool :=
  let c := s.graph.relay
  .read fun h => fetch (IteratorRelay.target s h i) fun id =>
    (IteratorTrapVM.capture c c.outer (key "getPrototypeOf")).bind fun _ => .read fun t =>
      (record c.log "getPrototypeOf" (probe t id)).bind fun _ => lineage s id p

theorem inherits_eq (s : IteratorRelay.State) (i p : ObjectId) (h : Memory) :
    effect (inherits s i p) h = IteratorRelay.inherits s h i p := by
  dsimp only [inherits,IteratorRelay.inherits]
  rw [effect,Flow.Linear.lookup]
  apply continue_eq
  intro id
  rw [sequence,IteratorTrapVM.capture_eq]
  apply continue_eq
  rintro ⟨_,t⟩
  dsimp only
  rw [effect,Flow.Linear.resume,record_eq]
  apply continue_eq
  exact lineage_eq s id p

theorem walked {b : Bool} (ran : Ends (inherits s i j) h b t) :
    IteratorRelay.Followed s h i j b t := by
  rw [relation,Flow.Linear.runs_iff,inherits_eq] at ran
  exact IteratorRelay.followed ran

theorem nested_probes {b : Bool} (ran : Ends (inherits s i j) h b t)
    (redirected : IteratorRelay.target s h i = some s.graph.relay.outer) :
    ∀ name, name = "getPrototypeOf" ∨ name = "isExtensible" →
      IteratorApply.Read hooks.call t s.graph.relay.handler (key name) .undef := by
  obtain ⟨id,_,_,base,_,same,_,_,resolved,_⟩ := walked ran
  rw [redirected] at same
  cases same
  intro name valid
  exact IteratorApply.read_iff.mpr ((IteratorRelay.nested_fallback resolved).2 name valid)

end JsProof.JSCert.Registered.IteratorForwarding

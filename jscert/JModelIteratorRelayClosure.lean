import JModelIteratorRelaySetup
import JModelIteratorTrapReflect

/-!
Capture the handler lookup receiver in an internal table after a fresh allocation. A missing method allocates nothing.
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
open FromClient (allocate)
open IteratorRelay (binding methodId)
open IteratorTrace (save)
abbrev Action := Code Memory (Objects.Completion V)

def close (target receiver : ObjectId) : Code Memory ObjectId :=
  (allocate ordinaryFunction).bind fun id => .read fun h =>
    let entry := IteratorTrace.Code.item target receiver
    .write (save h {(data h) with methods := (id,entry) :: (data h).methods}) (.done id)

theorem close_eq (target receiver : ObjectId) (h : Memory) :
    effect (close target receiver) h = some (IteratorRelay.closeOver h target receiver) := rfl

theorem closure (made : Ends (close target i) h fn t) :
    h.node fn = none ∧ binding t fn = some ⟨target,.object i,[]⟩ := by
  rw [relation,Flow.Linear.runs_iff,close_eq] at made
  have ok := IteratorRelay.captures h target i
  rw [Option.some.inj made] at ok
  exact ok

def capture (s : IteratorRelay.State) (k : Key) : Objects.Completion V → Action
  | .normal (.object fn) => insist (methodId s k fn) <|
      (close fn s.graph.relay.outer).bind fun id => .done (.normal (.object id))
  | .normal (.primitive .undef) => .done (.normal .undef)
  | _ => .blocked "expected a method or undefined"

theorem capture_eq (s : IteratorRelay.State) (k : Key) (r : Objects.Completion V) (h : Memory) :
    effect (capture s k r) h = IteratorRelay.bindResult s k (r,h) := by
  cases r with
  | normal v =>
    cases v with
    | object fn =>
      rw [capture,IteratorRelay.bindResult]
      cases methodId s k fn <;> rfl
    | primitive d => cases d <;> rfl
    | symbol => rfl
  | _ => rfl

theorem matched (hit : Ends (capture s k (.normal (.object fn))) h (.normal (.object i)) t) :
    methodId s k fn = true ∧ h.node i = none ∧
    binding t i = some ⟨fn,.object s.graph.relay.outer,[]⟩ := by
  rw [relation,Flow.Linear.runs_iff,capture_eq] at hit
  exact IteratorRelay.bound_function hit

end JsProof.JSCert.Registered.IteratorForwarding

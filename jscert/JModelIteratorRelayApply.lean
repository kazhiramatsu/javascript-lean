import JModelIteratorRelayAncestry
import JModelIteratorConcatSource

/-!
For the nested receiver, turn the arguments into an array, read it back, then allocate a proxy that points to the captured handler proxy.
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
open IteratorTrace (save)
open BoundForward (Binding)

def newProxy (c : Observer) : Code Memory ObjectId :=
  (FromClient.allocate {}).bind fun i => .read fun h =>
    .write (save h {(data h) with classes := [("relay",i),("target",c.outer)]}) (.done i)

theorem newProxy_eq (c : Observer) (h : Memory) :
    effect (newProxy c) h = some (IteratorRelay.newProxy h c) := rfl

def applyMethod (s : IteratorRelay.State) (b : Binding) (args : List V) : Action :=
  let c := s.graph.relay
  insist (decide (s.identity = some b.target) && decide (b.receiver = .object c.outer)) <|
    (ConcatArrays.array args).bind fun list => (IteratorAuditLog.read list).bind fun
      | [] => (newProxy c).bind fun i => .done (.normal (.object i))
      | _ => .blocked "expected an empty argument list"

theorem apply_eq (s : IteratorRelay.State) (b : Binding) (args : List V) (h : Memory) :
    effect (applyMethod s b args) h = IteratorRelay.applyIdentity s h b args := by
  dsimp only [applyMethod,IteratorRelay.applyIdentity]
  rw [Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,ConcatArrays.array_eq,IteratorConcatArrays.array,IteratorTrace.array]
  cases Arrays.literal (some IteratorTrace.arrayProto) (args.map some) with
  | none => rfl
  | some obj =>
    dsimp only [IteratorTrace.allocate,Option.bind_eq_bind,Option.bind_some,pure]
    rw [sequence,IteratorAuditLog.read_eq]
    cases IteratorStream.readArray (h.allocate obj).2 (h.allocate obj).1 with
    | none => rfl
    | some items => cases items <;> rfl

theorem applied {b : Binding} (ok : Ends (applyMethod s b args) h (.normal (.object i)) t) :
    s.identity = some b.target ∧ b.receiver = .object s.graph.relay.outer ∧
    ∃ list u, Ends (ConcatArrays.array args) h list u ∧
      Ends (IteratorAuditLog.read list) u [] u ∧ u.node i = none ∧
      IteratorRelay.innerTarget t i = some s.graph.relay.outer := by
  rw [applyMethod] at ok
  rw [AsyncMachine.checked,Bool.and_eq_true_iff,AsyncMachine.bind] at ok
  obtain ⟨⟨fn,recv⟩,list,u,made,ran⟩ := ok
  rw [AsyncMachine.bind] at ran
  obtain ⟨items,z,read,rest⟩ := ran
  have same : z = u := by
    rw [relation,Flow.Linear.runs_iff,IteratorAuditLog.read_eq] at read
    cases e : IteratorStream.readArray u list <;> rw [e] at read <;> cases read <;> rfl
  cases same
  cases items with
  | nil =>
    rw [relation,Flow.Linear.runs_iff] at rest
    change some (Objects.Completion.normal (Objects.Value.object (IteratorRelay.newProxy u s.graph.relay).1),
      (IteratorRelay.newProxy u s.graph.relay).2) = _ at rest
    cases rest
    exact ⟨of_decide_eq_true fn,of_decide_eq_true recv,_,_,made,read,IteratorRelay.inner_proxy ..⟩
  | cons => cases relation.mp rest

end JsProof.JSCert.Registered.IteratorForwarding

import JModelIteratorRelayApply
import JModelIteratorLiveBody

/-!
The bound arrow dispatch ignores its incoming receiver. The relay instead invokes the stored identity method with the stored receiver.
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
open IteratorRelay (binding ops)
open Flow.Linear (onBlocked resume_effect)
open BoundForward (Binding)

def arrow (s : IteratorRelay.State) (fn : ObjectId) (args : List V) : Action :=
  insist args.isEmpty <|
    if fn = s.next then IteratorReplacement.allocate ⟨false,.number (.ofNat s.initial)⟩
    else insist (decide (s.leave = some fn)) (IteratorReplacement.allocate ⟨true,.undef⟩)

theorem arrow_eq (s : IteratorRelay.State) (fn : ObjectId) (self : V) (args : List V) (h : Memory) :
    effect (arrow s fn args) h = IteratorRelay.arrow s h fn self args := by
  rw [arrow,Flow.Linear.test,IteratorRelay.arrow]
  apply continue_eq
  rintro ⟨⟩
  by_cases next : fn = s.next
  · rw [ite_eq_left next,ite_eq_left next]
    rfl
  · rw [ite_eq_right next,ite_eq_right next,Flow.Linear.test]
    rfl

def call (s : IteratorRelay.State) (fn : ObjectId) (args : List V) : Action :=
  .read fun h => fetch (binding h fn) fun b =>
    match s.mode with
    | .bind _ => arrow s b.target (b.args ++ args)
    | .relay => applyMethod s b args

theorem call_eq (s : IteratorRelay.State) (fn : ObjectId) (self : V) (args : List V) (h : Memory) :
    effect (call s fn args) h = IteratorRelay.invoke s fn self args h := by
  rw [call,effect,Flow.Linear.lookup,IteratorRelay.invoke]
  apply continue_eq
  intro b
  cases s.mode with
  | bind _ => exact arrow_eq _ _ b.receiver _ _
  | relay => exact apply_eq _ _ _ _

def send (s : IteratorRelay.State) (fn : ObjectId) (args : List V) : Action :=
  onBlocked (call s fn args) (emit IteratorTrace.stuck)

theorem send_eq (s : IteratorRelay.State) (fn : ObjectId) (self : V) (args : List V) (h : Memory) :
    effect (send s fn args) h = some ((ops s).call fn self args h) := by
  change _ = some ((IteratorRelay.invoke s fn self args h).getD (IteratorTrace.stuck h))
  rw [send,onBlocked,effect,resume_effect,call_eq s fn self]
  cases IteratorRelay.invoke s fn self args h <;> rfl

theorem forwards (s : IteratorRelay.State) (fn : ObjectId) (self : V) (args : List V) :
    Ends (send s fn args) h answer.1 answer.2 ↔ (ops s).call fn self args h = answer := by
  rw [relation,Flow.Linear.runs_iff,send_eq s fn self,Option.some.injEq]

end JsProof.JSCert.Registered.IteratorForwarding

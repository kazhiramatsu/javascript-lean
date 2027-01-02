import JModelIteratorRelayProperty

/-!
Use the shared bound call for the entry method, cached next and live return. Only nullish entry methods fall back to the caller.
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
open IteratorRelay (ops)
open Iteration (openMethod requireObject)

def dispatch (s : IteratorRelay.State) : V → Action
  | .object fn => .read fun h =>
    if (ops s).callable h fn then send s fn [] else .done .typeError
  | _ => .done .typeError

theorem dispatch_eq (s : IteratorRelay.State) (i : ObjectId) (method : V) (h : Memory) :
    effect (dispatch s method) h = some (Keyed.Constructor.call (ops s) h i [] method) := by
  cases method with
  | object fn =>
    rw [dispatch,effect,Keyed.Constructor.call]
    cases (ops s).callable h fn with
    | true => exact send_eq s fn (.object i) [] h
    | false => rfl
  | _ => rfl

abbrev Opened := Code Memory (Objects.Completion ObjectId)

def require : Objects.Completion V → Opened
  | .normal (.object i) => .done (.normal i)
  | .throwValue e => .done (.throwValue e)
  | _ => .done .typeError

theorem require_eq (out : Response) :
    effect (require out.1) out.2 = some (requireObject out) := by
  obtain ⟨exit,t⟩ := out
  cases exit with
  | normal v => cases v <;> rfl
  | _ => rfl

def start (s : IteratorRelay.State) (i : ObjectId) : Objects.Completion V → Opened
  | .normal (.primitive .null) | .normal (.primitive .undef) => .done (.normal i)
  | .normal method => (dispatch s method).bind require
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem started (s : IteratorRelay.State) (i : ObjectId) (r : Objects.Completion V) (h : Memory) :
    effect (start s i r) h = some (openMethod (ops s) i (r,h)) := by
  cases r with
  | normal v =>
    cases v with
    | object fn =>
      change effect ((dispatch s (.object fn)).bind require) h = _
      rw [sequence,dispatch_eq s i]
      exact require_eq _
    | primitive d => cases d <;> rfl
    | symbol => rfl
  | _ => rfl

end JsProof.JSCert.Registered.IteratorForwarding

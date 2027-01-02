import JModelAsyncMachine
import FlowCallbackReceiver
import FlowForwardAgreement
import FlowBoundMethods
import Test262ThisForward

/-!
Separate receiver binding from the mechanism used to enter an ordinary
function. Each indirect route has its own machine execution, including a
real request to the target. A bound call ignores the incoming receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ThisEntry
open Test262 Test262.ThisForward
open FunctionThis (target box global arrayArgs)
open DescriptorScripts (Store V)
open Flow.Linear (Code)
open AsyncMachine (Ends)

variable {strict : Bool} {h t u : Store} {x y : V} {m : Method}

def receive (strict : Bool) (x : V) :=
  Flow.CallbackReceiver.bind (box .here) (global .here) strict x

theorem receive_iff : Ends (receive strict x) h y t ↔ ThisForward.Frame strict h x y t :=
  Flow.CallbackReceiver.trace_iff

def invoke (strict : Bool) (h : Store) (x : V) (q : Objects.FunctionDispatch.Request)
    (y : V) (t : Store) :=
  Flow.VM.Trace (Flow.Forward.Profile.expand (FunctionThis.enter .here strict))
    (Flow.VM.start (Flow.Forward.run
      (Flow.Forward.Profile.basic (fun _ i => i == target) arrayArgs)
      x q (.object target)) h) (Flow.VM.start (.done (.ok y)) t)

def bound (strict : Bool) (h : Store) (x other y : V) (t : Store) :=
  Flow.VM.Trace (Flow.BoundMethods.dispatch (FunctionThis.enter .here strict))
    (Flow.VM.start (Flow.BoundMethods.invoke (ThisForward.bind x) other []) h)
    (Flow.VM.start (.done (.normal y)) t)

def Route (strict : Bool) (h : Store) (x : V) (y : V) (t : Store) : Method → Prop
  | .plain => Ends (receive strict x) h y t
  | .call => invoke strict h x (.call []) y t
  | .apply => invoke strict h x (.apply .undef) y t
  | .bound => ∀ other, bound strict h x other y t

theorem invoked {q : Objects.FunctionDispatch.Request} :
    invoke strict h x q y t ↔
      Objects.FunctionDispatch.run (fun _ i => i == target) arrayArgs
        (FunctionThis.enter .here strict) h x q (.object target) = some (.normal y,t) :=
  Flow.Forward.Profile.run_iff (out := .normal y)

theorem rebound {other : V} :
    bound strict h x other y t ↔ dispatch strict h x .bound = some (.normal y,t) := by
  rw [bound,Flow.VM.execution_iff,Flow.BoundMethods.call_iff,prior_receiver]

theorem route_iff : Route strict h x y t m ↔ ThisForward.Frame strict h x y t := by
  cases m with
  | plain => exact receive_iff
  | call => exact invoked.trans (dispatch_iff (m := .call))
  | apply => exact invoked.trans (dispatch_iff (m := .apply))
  | bound =>
    constructor
    · exact fun ok => dispatch_iff.mp (rebound.mp (ok .undef))
    · exact fun ok _ => rebound.mpr (dispatch_iff.mpr ok)

theorem all_routes : Ends (receive strict x) h y t ↔ ∀ method, Route strict h x y t method :=
  ⟨fun ok _ => route_iff.mpr (receive_iff.mp ok),fun ok => ok .plain⟩

theorem resume {A : Type} {a : A} {k : V → Code Store A}
    (method : Method) :
    Ends ((receive strict x).bind k) h a u ↔
    ∃ v s, Route strict h x v s method ∧ Ends (k v) s a u := by
  rw [AsyncMachine.bind]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (receive_iff.trans route_iff.symm) Iff.rfl

theorem fresh (hit : Route false h x y t m)
    (primitive : Objects.ArrayCallback.boxable x = true) :
    ∃ i o, y = .object i ∧ Objects.Assign.wrapper (FunctionThis.wrapperProto .here) x = some o ∧
      h.node i = none ∧ t.node i = some o ∧ t.extra = ForwardReceiver.remember h.extra i x :=
  boxed ((dispatch_iff (m := m)).mpr (route_iff.mp hit)) primitive

end JsProof.JSCert.Registered.ThisEntry

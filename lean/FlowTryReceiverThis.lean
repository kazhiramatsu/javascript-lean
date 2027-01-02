import FlowTryCatchFrame
import FlowCallbackReceiver
import Test262TryReceiverBinding

/-!
OrdinaryCallBindThis precedes the setter. A non-strict bare
call selects the global receiver. A method call keeps the original
receiver. A strict call with undefined does not enter the setter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryReceiverComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V)
open TryCatchComposition (Statement Handler value value_eq value_iff property property_eq
  write write_eq localBlock local_eq accept accept_eq)
open TryReceiver (Write noBox text flag)
open Values (Text)
abbrev Script := TryReceiver.Program
variable {s t : World} {p : Script} {w : Write} {v : V} {strict : Bool}

def put (i : Nat) (name : String) (v : V) : Code World Unit :=
  .read fun h =>
    fetch (Objects.set TryCatch.calls h i (TryCatch.key name) v (.object i) h.nodes.length) fun
      | (.normal true,t) => .write t (.done ())
      | _ => .blocked "failed to install the property"

theorem put_eq (i name v s) : store (put i name v) s = TryReceiver.put s i name v := by
  rw [put,store_read,store_fetch,TryReceiver.put]
  apply continue_eq
  rintro ⟨status,t⟩
  cases status with
  | normal b => cases b <;> rfl
  | _ => rfl

theorem put_iff {i name} : Trace (put i name v) s () t ↔
    Objects.Set TryCatch.calls s i (TryCatch.key name) v (.object i) s.nodes.length (.normal true,t) := by
  rw [Trace,store_trace,put_eq,TryReceiver.put_iff]

def dispatch (w : Write) (strict : Bool) (arg : V) : Code World Unit :=
  (Flow.CallbackReceiver.bind noBox 1 strict arg).bind fun
    | .object i => put i w.name w.valueOf
    | _ => .blocked "expected an object receiver"

theorem dispatch_eq (w strict arg s) :
    store (dispatch w strict arg) s = Write.dispatch w strict arg s := by
  rw [dispatch,store_bind,Flow.CallbackReceiver.bind_eq,Write.dispatch]
  apply continue_eq
  rintro ⟨receiver,u⟩
  cases receiver with
  | object i => exact put_eq i _ _ u
  | _ => rfl

theorem dispatch_iff : Trace (dispatch w strict v) s () t ↔ w.Executed strict v s t := by
  rw [Trace,store_trace,dispatch_eq,TryReceiver.dispatch_iff]

theorem bare : Trace (dispatch w false .undef) s () t ↔
    Trace (put 1 w.name w.valueOf) s () t := by
  rw [dispatch_iff,TryReceiver.direct,put_iff]

theorem method : Trace (dispatch w strict (.object 2)) s () t ↔
    Trace (put 2 w.name w.valueOf) s () t := by
  rw [dispatch_iff,TryReceiver.method,put_iff]

theorem strict_undefined : ¬ Trace (dispatch w true .undef) s () t :=
  fun h => TryReceiver.strict_no_receiver w s t (dispatch_iff.mp h)

def install (v : V) : Code World V :=
  (value false "obj").bind fun
    | .object i => (put i "test" v).bind fun _ => property (.object i) "test"
    | _ => .blocked "missing method receiver"

theorem install_eq (v s) : effect (install v) s = TryReceiver.install s v := by
  rw [install,sequence,value_eq,TryReceiver.install]
  cases TryCatch.fetch false "obj" s with
  | none => rfl
  | some receiver =>
    cases receiver with
    | object i =>
      dsimp only [Option.map,Option.bind,Bind.bind]
      rw [resume,put_eq]
      cases TryReceiver.put s i "test" v with
      | none => rfl
      | some u =>
        dsimp only [Option.bind,Bind.bind]
        rw [property_eq]
        cases TryCatch.property u (.object i) "test" <;> rfl
    | _ => rfl

end JsProof.Test262.TryReceiverComposition

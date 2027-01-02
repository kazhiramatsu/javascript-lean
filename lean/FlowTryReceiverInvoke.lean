import FlowTryReceiverThis
import Test262TryReceiverLaws

/-!
The caught value is a function, not a reference. Replacement mutates
the method property and assigns the selected function to e before
fetching it for the bare call. Three lexical probes use distinct
observation names before, inside, and after the handler.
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
variable {s t : World} {p : Script} {w : Write} {v : V} {strict : Bool}

def attempt (p : Script) : Statement :=
  match p.src with
  | .localName .. => (value false "foo").bind fun f => .done (.thrown f)
  | .method => (install (.object 9)).bind fun f => .done (.thrown f)
  | _ => .done (.thrown (.object 9))

theorem attempt_eq (p s) : effect (attempt p) s = TryReceiver.Program.attempt p s := by
  unfold attempt TryReceiver.Program.attempt
  cases p.src with
  | localName =>
    rw [sequence,value_eq]
    cases TryCatch.fetch false "foo" s <;> rfl
  | method =>
    rw [sequence,install_eq]
    apply continue_eq
    rintro ⟨_,_⟩;rfl
  | _ => rfl

def rebind (p : Script) : Code World Unit :=
  match p.src with
  | .replace _ => (install (.object 10)).bind fun v => write false "e" v
  | _ => .done ()

theorem rebind_eq (p s) : store (rebind p) s = TryReceiver.Program.rebind p s := by
  unfold rebind TryReceiver.Program.rebind
  cases p.src with
  | replace =>
    rw [store_bind,install_eq]
    apply continue_eq
    rintro ⟨v,u⟩; exact write_eq _ _ _ _
  | _ => rfl

def invoke (p : Script) : Code World Unit :=
  (value false "e").bind fun f => fetch (p.target f) fun body => dispatch body false .undef

theorem invoke_eq (p s) : store (invoke p) s = TryReceiver.Program.invoke p s := by
  rw [invoke,store_bind,value_eq,TryReceiver.Program.invoke]
  cases TryCatch.fetch false "e" s with
  | none => rfl
  | some v =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [store_fetch]
    exact continue_eq fun body => dispatch_eq body false .undef s

theorem invoke_iff : Trace (invoke p) s () t ↔
    ∃ f body, Trace (value false "e") s f s ∧ p.target f = some body ∧
      Trace (put 1 body.name body.valueOf) s () t := by
  rw [Trace,store_trace,invoke_eq,TryReceiver.invoked_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr value_iff.symm (and_congr Iff.rfl (dispatch_iff.symm.trans bare))

def probe (x name : String) (expected : Text) : Code World Unit :=
  (value false x).bind fun
    | .primitive v => write false name (flag (Harness.strict v (.text expected)))
    | _ => .blocked "expected a primitive lexical value"

theorem probe_eq (x name expected s) :
    store (probe x name expected) s = TryReceiver.probe x name expected s := by
  rw [probe,store_bind,value_eq,TryReceiver.probe]
  cases TryCatch.fetch false x s with
  | none => rfl
  | some v =>
    cases v with
    | primitive => exact write_eq _ _ _ _
    | _ => rfl

end JsProof.Test262.TryReceiverComposition

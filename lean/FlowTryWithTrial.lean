import FlowTryWithObject
import Test262TryWithFlow

/-!
The throw operand is evaluated after the first assignment. The
catch checks the actual payload before updating the same property.
A cleanup, when present, writes the second property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryWithComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Implements Block)
open ThrowAlias (World str field invoke)
open Values (Text)
open TryWith (ctx objectRecord V)
variable {s t : World} {v : V} {x : String}
open TryWith (Trial Payload)
variable {trial : Trial} {pre cleanup : Text}

def payload : Payload → Code World V
  | .literal x => .done (str x)
  | .reference n => retrieve n

theorem payload_eq (p : Payload) (s : World) : effect (payload p) s = p.get s := by
  cases p with
  | literal => rfl
  | reference => exact retrieve_eq ..

def change (name : String) : Option Text → Code World Unit
  | none => .done ()
  | some next => write name (str next)

theorem change_eq (name : String) (value : Option Text) (s : World) :
    store (change name value) s = TryWith.change name value s := by
  cases value with
  | none => rfl
  | some => exact write_eq ..

def body (p : Trial) : Block World V :=
  (change "p1" p.before).bind fun _ =>
    (payload p.payload).bind fun x => .done (.thrown x)

theorem body_eq (p : Trial) : Implements (body p) p.body := by
  intro s
  rw [body,resume,change_eq,Trial.body]
  apply continue_eq; intro t
  rw [sequence,payload_eq]; rfl

def handler (p : Trial) : TryFlowComposition.Catch World V :=
  fun thrown => insist (decide (thrown = str p.expected)) <|
    (change "p1" p.after).bind fun _ => .done (.normal (p.after.map str))

theorem handles (p : Trial) :
    TryFlowComposition.Handles (some (handler p)) (some p.handler) := by
  intro thrown s
  rw [handler,test,Trial.handler]
  apply continue_eq; intro _
  rw [resume,change_eq]; rfl

def put (name : String) (value : Text) : Block World V :=
  (write name (str value)).bind fun _ => .done (.normal (some (str value)))

theorem put_eq (name : String) (value : Text) :
    Implements (put name value) (TryWith.put name value) := by
  intro s
  rw [put,resume,write_eq,TryWith.put]; rfl

def finish (p : Trial) := p.cleanup.map (put "p2")

theorem cleans (p : Trial) : TryFlowComposition.Cleans (finish p) p.finish := by
  rw [finish,Trial.finish]
  cases p.cleanup with
  | none => exact trivial
  | some value => exact put_eq "p2" value

def normal : TryFlow.Result V → Code World Unit
  | .normal _ => .done ()
  | _ => .blocked "uncaught with completion"

def attempt (p : Trial) :=
  (TryFlowComposition.protect .undef (body p) (some (handler p)) (finish p)).bind normal

theorem attempt_eq (p : Trial) (s : World) : store (attempt p) s = p.run s := by
  rw [attempt,store_bind,TryFlowComposition.protect_eq (body_eq p) (handles p) (cleans p),Trial.run]
  apply continue_eq; rintro ⟨out,t⟩; cases out <;> rfl

theorem attempt_iff : Trace (attempt trial) s () t ↔ trial.Changes s t := by
  rw [Trace,store_trace,attempt_eq,TryWith.run_iff,TryWith.changes_iff]

end JsProof.Test262.TryWithComposition

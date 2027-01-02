import FlowErrorTextRun
import FlowErrorFamilyInvoke
import FlowTryFlowRun
import Test262TryErrors

/-!
The two extra argument strings have no effects and do not supply
options. Convert the message before allocating the Error and retain
the same object identity through the throw and string conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryErrorsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World)
open GeneratorMeta (V)
open TryErrors (Trial Invocation Argument ops calls)
open TryFlowComposition (Block Catch Handles Cleans Implements protect)
open Values (Text)
abbrev Store := TryErrors.State
variable {s t : Store} {trial : Trial} {h u : World} {v : V}

def create (p : Invocation) : Code World V :=
  fetch p.arg.convert fun msg =>
    ErrorFamilyComposition.invoke p.family.name p.construct (.given msg)

theorem create_eq (p : Invocation) (w : World) :
    effect (create p) w = p.create w := by
  rw [create,Invocation.create]
  apply lookup_eq; intro msg; exact ErrorFamilyComposition.invoke_eq ..

theorem create_iff {p : Invocation} :
    Trace (create p) h v u ↔ p.create h = some (v,u) := by
  rw [Trace,trace_iff,create_eq]

theorem extra {p : Invocation} {a b : Text} :
    Trace (create {p with extra := some (a,b)}) h v u ↔
    Trace (create {p with extra := none}) h v u := Iff.rfl

def string (value : V) : Code World Text :=
  (ErrorFamilyComposition.heap.lift id (ErrorTextComposition.invoke ops calls value)).bind fun
    | .normal (.primitive (.text output)) => .done output
    | _ => .blocked "expected normal text from the caught Error"

theorem string_eq (value : V) (w : World) :
    effect (string value) w = TryErrors.toString w value := by
  rw [string,sequence,lift_eq,ErrorTextComposition.invoke_eq,TryErrors.toString]
  dsimp only [ErrorFamilyComposition.heap,projection]
  rcases Objects.ErrorText.invoke ops calls w.heap value with _|⟨status,_⟩
  · rfl
  · cases status with
    | normal x =>
      cases x with
      | primitive d => cases d <;> rfl
      | _ => rfl
    | _ => rfl

theorem string_iff {r : Text} :
    Trace (string v) h r u ↔ TryErrors.toString h v = some (r,u) := by
  rw [Trace,trace_iff,string_eq]

def world : Projection World Store :=
  projection TryErrors.State.world (fun a w => {a with world := w})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def attempt (p : Trial) : Block Store V :=
  world.lift TryFlow.Result.thrown (create p.call)

theorem attempt_eq (p : Trial) : Implements (attempt p) p.attempt := by
  intro a
  rw [attempt,lift_eq,create_eq,Trial.attempt]
  dsimp only [world,projection]
  rcases p.call.create a.world with _|⟨_,_⟩ <;> rfl

def handler (p : Trial) : Catch Store V := fun value =>
  (world.lift id (string value)).bind fun output =>
    insist (decide (output = p.expected)) (.done (.normal (some .undef)))

theorem handles (p : Trial) : Handles (some (handler p)) (some p.handler) := by
  intro value a
  rw [handler,sequence,lift_eq,string_eq,Trial.handler]
  dsimp only [world,projection]
  rcases TryErrors.toString a.world value with _|⟨output,w⟩
  · rfl
  · exact test ..

end JsProof.Test262.TryErrorsComposition

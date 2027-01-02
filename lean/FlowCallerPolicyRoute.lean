import FlowCallerPolicyForward

/-!
Route through the actual wrapper or accessor before handling the
assertion. The wrapper bodies in this grammar do not inspect their
arguments. The assigned value is materialized on a setter's normal
return even when only the kind of completion affects the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallerPolicyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open GeneratorMeta (V key str num)
open Values (Text)
open Objects (Object ObjectId Heap Calls)
open FunctionAccess (Store Log property receiver readEvent)
open CallerPolicy (Policy Answer Mode Kind Form Via Arg Stack Site SourceKind End
  ordinary localStrict memory opOf getter Access Reads Execution plainResult activeResult)
open StrictCallerComposition (Reply Action)
variable {h t : Store} {pol : Policy} {form : Form} {start log : Log}
  {m : Mode} {p : CallerPolicy.Program} {out : End} {reply : Reply}

open StrictCallerComposition (resumeAccess resume_eq returned)
open CallerPolicy (deliver)

def route (form : Form) (child : Action) : Action :=
  match form with
  | .through v => relay v 8 true fun _ _ _ => child
  | .wrapper v => relay v 8 false fun _ _ _ => child
  | .alternate .bound => relay (.dispatch .bind .nil) 6 false fun _ _ _ => child
  | .accessor literal write => resumeAccess (key "foo") literal (opOf write) child
  | .alternate .getter => resumeAccess (key "gNonStrict") true .read child
  | _ => child

def projected : Form → Reply → Reply
  | .accessor _ write => returned (opOf write)
  | .alternate .getter => returned .read
  | _ => id

theorem route_eq (form child h) :
    effect (route form child) h = (effect child h).map fun r => (projected form r.1,r.2) := by
  have unchanged : ∀ (a : Action), effect a h = (effect a h).map fun r => (id r.1,r.2) := by
    intro a
    cases effect a h <;> rfl
  cases form with
  | through v | wrapper v => rw [route,relay_eq]; exact unchanged child
  | accessor literal write => exact resume_eq ..
  | alternate kind =>
    cases kind with
    | bound => rw [route,relay_eq]; exact unchanged child
    | getter => exact resume_eq ..
    | _ => exact unchanged child
  | _ => exact unchanged child

theorem delivered (form result) :
    deliver form (projected form result) = deliver form result := by
  cases form with
  | accessor _ write => cases write <;> cases result <;> rfl
  | alternate kind => cases kind <;> cases result <;> rfl
  | _ => rfl

end JsProof.Test262.CallerPolicyComposition

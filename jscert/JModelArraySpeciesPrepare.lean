import JModelArraySpeciesSetup

/-! Install the callback after the constructor and the source array.
A real closure with a prototype is allocated even for a constant mapper. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesProperties (Operation prepareCallback)
open Test262.SpeciesScripts (initial register)

def callbackClosure (arity : Nat) (body : Option SpeciesScripts.Body) : Code (Option V) :=
  (newClosure arity).bind fun fn =>
  match body with
  | none => .done (some (.object fn))
  | some b => .read fun t => .write (register t fn b) (.done (some (.object fn)))

def prepareHandler : Operation → Code (Option V)
  | .flat => .done none
  | .map _ => callbackClosure 0 none
  | .filter => callbackClosure 0 (some .pass)
  | .flatMap => callbackClosure 1 (some .identity)

theorem handler_effect (op h) : effect (prepareHandler op) h = some (prepareCallback h op) := by
  cases op <;> rfl

def prepare (prog : SpeciesProperties.Program) : Code SpeciesProperties.Plan :=
  setup prog.global prog.source prog.items prog.nested fun actor i =>
    (prepareHandler prog.op).bind fun cb => .done ⟨prog.ctor,actor,i,prog.op,cb⟩

theorem prepare_effect (prog) : effect (prepare prog) initial = prog.prepare := by
  rw [prepare]
  rw [setup_effect (A:=SpeciesProperties.Plan) (f := fun actor i t =>
    let (cb,h) := prepareCallback t prog.op
    some (⟨prog.ctor,actor,i,prog.op,cb⟩,h))]
  · rfl
  intro actor i t
  rw [sequence,handler_effect]
  cases prepareCallback t prog.op
  rfl

def prepareCopy (prog : SpeciesEditProperties.Program) : Code SpeciesEditProperties.Plan :=
  setup prog.global prog.source prog.items prog.nested fun actor i =>
    .done ⟨prog.ctor,actor,i,prog.method,prog.arguments⟩

theorem prepare_copy_effect (prog) : effect (prepareCopy prog) initial = prog.prepare := by
  rw [prepareCopy]
  rw [setup_effect (A:=SpeciesEditProperties.Plan) (f := fun actor i t =>
    some (⟨prog.ctor,actor,i,prog.method,prog.arguments⟩,t))]
  · rfl
  intros
  rfl

end JsProof.JSCert.Registered.SpeciesPropertyVM

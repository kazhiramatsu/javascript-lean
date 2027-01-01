import FlowClassInitialize
import Test262ClassStampFields

/-! A field initializer that invokes the writing helper retains its cell
    update and returns undefined. An exception skips the field definition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

def evaluateField (r owner : ObjectId) (f : Field) : Operation Datum :=
  (ClassFlow.action 2 ⟨owner,r,.undef⟩ f.init).bind fun out =>
    match f.init with
    | .capture _ => .done (out.map (fun _ => .undef))
    | _ => .done out

theorem evaluateField_iff (r owner : ObjectId) (f : Field) :
    Implements ClassFlow.machine (evaluateField r owner f)
      (fun h => fieldValue r owner h f) := by
  intro h out t
  have run : Implements ClassFlow.machine (ClassFlow.action 2 ⟨owner,r,.undef⟩ f.init)
      (fun h => perform (applyCode 2) h ⟨owner,r,.undef⟩ f.init) :=
    ClassFlow.action_iff (ClassFlow.calls 2) ⟨owner,r,.undef⟩ f.init
  dsimp only [evaluateField,fieldValue]
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,_,start,last⟩
    have ok : perform (applyCode 2) h ⟨owner,r,.undef⟩ f.init = some (v,_) := run.mp start
    rw [ok]
    cases x : f.init <;> rw [x] at last <;> cases last <;> rfl
  · intro ok
    obtain ⟨⟨v,u⟩,start,last⟩ := splitBind ok
    refine ⟨_,_,run.mpr start,?_⟩
    cases x : f.init <;> rw [x] at last <;> cases last <;> exact .done

def fields (r owner : ObjectId) : List Field → Operation Unit
  | [] => .done (.normal ())
  | f :: rest =>
    Flow.ObjectEffect.next (evaluateField r owner f) fun v =>
    Flow.ObjectEffect.next (Flow.ObjectEffect.lift (defineField r owner f v)) fun _ =>
    fields r owner rest

theorem fields_iff (r owner : ObjectId) (fs : List Field) :
    Implements ClassFlow.machine (fields r owner fs)
      (fun h => Stamp.fields r owner h fs) := by
  induction fs with
  | nil => exact Implements.done _
  | cons f rest ih =>
    exact Flow.ObjectEffect.chain (evaluateField_iff r owner f)
      (k := fun v => Flow.ObjectEffect.next (Flow.ObjectEffect.lift (defineField r owner f v))
        (fun _ => fields r owner rest))
      (g := fun v h => Objects.Compound.chain (defineField r owner f v h)
        (fun _ s => Stamp.fields r owner s rest))
      (fun v => Flow.ObjectEffect.chain (Flow.ObjectEffect.atomic (defineField r owner f v))
        (fun _ => ih))

def layer (r : ObjectId) (part : Layer) : Operation Unit :=
  Flow.ObjectEffect.next (ClassFlow.methods r part.owner part.methods)
    (fun _ => fields r part.owner part.fields)

theorem layer_iff (r : ObjectId) (part : Layer) :
    Implements ClassFlow.machine (layer r part) (fun h => installLayer r h part) :=
  Flow.ObjectEffect.chain (ClassFlow.methods_iff r part.owner part.methods)
    (fun _ => fields_iff r part.owner part.fields)

end JsProof.Test262.Classes.StampFlow

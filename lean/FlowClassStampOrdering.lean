import FlowClassStampConstruct

/-! Initialization order consequences of the Flow operations. They hold
    for arbitrary heaps and field lists in this class fragment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

theorem early_private {w : World} {receiver owner name}
    (absent : findSlot w.heap ⟨receiver,owner,name⟩ = none) (v : Datum) :
    let k : Frame := ⟨owner,receiver,.undef⟩
    Runs ClassFlow.machine (ClassFlow.body 1 k {effect := some (.read .self name)})
      w.heap .typeError w.heap ∧
    Runs ClassFlow.machine (ClassFlow.body 1 k {effect := some (.write .self name (.literal v))})
      w.heap .typeError w.heap ∧
    Runs ClassFlow.machine (ClassFlow.body 1 k {effect := some (.call .self name (.literal v))})
      w.heap .typeError w.heap := by
  obtain ⟨rd,wr,inv⟩ := early_private_access absent v
  exact ⟨(ClassFlow.body_iff (ClassFlow.calls 1) _ _).mpr rd,
    (ClassFlow.body_iff (ClassFlow.calls 1) _ _).mpr wr,
    (ClassFlow.body_iff (ClassFlow.calls 1) _ _).mpr inv⟩

theorem partial_commit {r owner : ObjectId} {f g : Field} {h h₁ h₂ h₃ : Store}
    {v : Datum} {e : Objects.Value}
    (eval : Runs ClassFlow.machine (evaluateField r owner f) h (.normal v) h₁)
    (put : defineField r owner f v h₁ = some (.normal (),h₂))
    (raise : Runs ClassFlow.machine (evaluateField r owner g) h₂ (.throwValue e) h₃)
    (rest : List Field) :
    Runs ClassFlow.machine (fields r owner (f :: g :: rest)) h (.throwValue e) h₃ := by
  rw [fields]
  refine Runs.bind_iff.mpr ⟨_,_,eval,?_⟩
  refine Runs.bind_iff.mpr ⟨_,_,Runs.action_iff.mpr put,?_⟩
  exact (fields_iff r owner _).mpr (abrupt_initializer ((evaluateField_iff _ _ _).mp raise) rest)

theorem duplicate {r : ObjectId} {h : Store} {part : Layer} {label first old rest}
    (head : part.methods = (label,first)::rest)
    (present : findSlot h ⟨r,part.owner,label⟩ = some old) :
    Runs ClassFlow.machine (layer r part) h .typeError h :=
  (layer_iff r part).mpr (duplicate_method head present)

theorem repeated_field {r owner : ObjectId} {label} {v : Datum} {h : Store} {old}
    (present : findSlot h ⟨r,owner,label⟩ = some old) (rest : List Field) :
    Runs ClassFlow.machine (fields r owner (⟨label,true,.value (.literal v)⟩::rest))
      h .typeError h :=
  (fields_iff r owner _).mpr (field_reinstall present)

end JsProof.Test262.Classes.StampFlow

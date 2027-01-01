import JModelFiles
import JModelClass
import FlowClassFile
import FlowClassDecimalFile
import FlowClassEvalFile
import FlowClassScopeFile
import FlowTemporalPropertyFile
import FlowTemporalPropertyResource
import FlowTemporalPropertyEdition
import FlowTemporalPropertyAtomics
import FlowTemporalPropertyIntl
import FlowAsyncElementsFieldsFile
import FlowAsyncElementsPrivateFile
import FlowTemporalBrandFile

/-!
Class field and built-in projections. For decimal lowering and the
field evaluator, the reusable decoder yields the original token stream.
The subsequent derivation still has to provide the complete lowering or
parse relation on precisely those tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

private theorem decoded_tokens {T : Type} {l : String → JsProof.Result T} {f : T → Prop} :
    Accepted sys s l some mode src f ↔ ∃ ts, LexedWith l mode src ts ∧ f ts := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,h,eq,k⟩
    cases eq
    exact ⟨ts,h,k⟩
  · rintro ⟨ts,h,k⟩; exact ⟨ts,ts,h,rfl,k⟩

/-- The coarse class program and the stepwise dispatcher agree even
when the consumer specifies both the final store and the external frame. -/
theorem class_final {machine : Flow.System (Classes.Store × W) Q R}
    {w z : W} {p : Classes.Program} {n : Nat} {t : Classes.Store} :
    Flow.Runs machine (ClassProgram.program n p) (Classes.empty,w) () (t,z) ↔
      p.statements ≠ [] ∧ Classes.ClassFlow.Execution n p t ∧ w = z := by
  rw [ClassProgram.program_iff, Classes.ClassFlow.Execution, Classes.PropertyFlow.execution_iff]
  constructor
  · rintro ⟨live,i,init,done,frame⟩
    exact ⟨live,⟨i,init,Classes.ClassFlow.embedded.mpr done⟩,frame⟩
  · rintro ⟨live,⟨i,init,done⟩,frame⟩
    exact ⟨live,i,init,Classes.ClassFlow.embedded.mp done,frame⟩

theorem class_script :
    Classes.Pass mode src ↔
      Accepted sys s Classes.lexAll Classes.parse mode src
        (fun p => p.statements ≠ [] ∧ ∃ n, Classes.ClassFlow.Success p n) := by
  rw [accepted_iff, ← Classes.ClassFlow.pass_iff]
  rfl

theorem class_decimal :
    Classes.DecimalKeys.Pass mode src ↔
      Accepted sys s Classes.DecimalKeys.lexAll some mode src
        (fun ts => ∃ tokens p, ts.any Classes.DecimalKeys.Token.isDecimal = true ∧
          Classes.DecimalKeys.Compiled [] ts tokens ∧ Classes.WithComputed.parse tokens = some p ∧
          p.statements ≠ [] ∧ Classes.ComputedFlow.Success p) := by
  rw [decoded_tokens, ← Classes.DecimalFlow.pass_iff]
  constructor
  · rintro ⟨ts,t,p,lex,k⟩; exact ⟨ts,lex,t,p,k⟩
  · rintro ⟨ts,lex,t,p,k⟩; exact ⟨ts,t,p,lex,k⟩

theorem class_field_eval :
    Classes.FieldEval.Pass mode src ↔
      Accepted sys s Classes.FieldEval.lexAll some mode src
        (fun ts => ∃ p, Classes.FieldEval.Parsed ts p ∧ Classes.FieldFlow.Success p mode) := by
  rw [decoded_tokens, ← Classes.FieldFlow.pass_iff]
  constructor
  · rintro ⟨ts,p,lex,k⟩; exact ⟨ts,lex,p,k⟩
  · rintro ⟨ts,lex,p,k⟩; exact ⟨ts,p,lex,k⟩

theorem public_fields :
    Classes.Fields.Pass mode src ↔
      Accepted sys s Classes.Fields.lexAll Classes.Fields.parse mode src
        (fun p => p.checks.any Classes.Fields.Check.descriptor = true ∧
          AsyncElementsComposition.PublicFields.Success p) := by
  rw [accepted_iff, ← AsyncElementsComposition.PublicFields.pass_iff]
  rfl

theorem private_scope :
    Classes.PrivateScope.Pass mode src ↔
      Accepted sys s Classes.PrivateScope.lexAll Classes.PrivateScope.parse mode src
        (fun p => p.cmds.any Classes.PrivateScope.Cmd.observed = true ∧
          Classes.ScopeFlow.Success p) := by
  rw [accepted_iff, ← Classes.ScopeFlow.pass_iff]
  rfl

theorem private_method_generator {helpers} :
    Classes.PrivateGenerator.Pass helpers mode src ↔
      Accepted sys s Classes.PrivateGenerator.lexAll Classes.PrivateGenerator.parse mode src
        (fun p => p.checks.any Classes.PrivateGenerator.Check.invoked = true ∧
          p.helpers = helpers ∧ AsyncElementsComposition.PrivateMethods.Success p) := by
  rw [accepted_iff, ← AsyncElementsComposition.PrivateMethods.pass_iff]
  rfl

theorem temporal_receiver :
    TemporalBrand.Pass mode src ↔
      Accepted sys s TemporalLex.lexAll TemporalBrand.parse mode src
        (TemporalBrandComposition.File mode) := by
  rw [accepted_iff, ← TemporalBrandComposition.pass_iff]
  rfl

theorem temporal_properties :
    TemporalMetadata.Pass mode src ↔
      Accepted sys s Values.Source.lexAll TemporalMetadata.parse mode src
        TemporalPropertyComposition.File := by
  rw [accepted_iff, ← TemporalPropertyComposition.pass_iff]
  rfl

theorem intl_properties :
    IntlProperty.Pass mode src ↔
      Accepted sys s Values.Source.lexAll IntlProperty.parse mode src
        IntlPropertyComposition.File := by
  rw [accepted_iff, ← IntlPropertyComposition.pass_iff]
  rfl

theorem resource_properties :
    ResourceMetadata.Pass mode src ↔
      Accepted sys s Values.Source.lexAll MethodMetadata.parse mode src
        ResourceMetadataComposition.File := by
  rw [accepted_iff, ← ResourceMetadataComposition.pass_iff]
  rfl

theorem edition_properties :
    EditionMetadata.Pass mode src ↔
      Accepted sys s Values.Source.lexAll MethodMetadata.parse mode src
        EditionMetadataComposition.File := by
  rw [accepted_iff, ← EditionMetadataComposition.pass_iff]
  rfl

theorem atomics_properties :
    AtomicsMetadata.Pass mode src ↔
      Accepted sys s Values.Source.lexAll MethodMetadata.parse mode src
        AtomicsMetadataComposition.File := by
  rw [accepted_iff, ← AtomicsMetadataComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files

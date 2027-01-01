import JModelFiles
import FlowClassElementsFile
import FlowClassForbiddenFile
import FlowClassGrammarFile
import FlowTemporalInvalidFile
import FlowTemporalBuiltinFile
import FlowConstructorCheckFile
import FlowConstructorCheckMethod
import FlowConstructorCheckDirectFile
import FlowTemporalNew
import FlowAsyncElementsFile
import FlowAsyncForWriteFile
import FlowAsyncParamsFile
import FlowAsyncParamsThrow

/-!
The primary grammar fixes each helper or method library. These adapters
pass the same parse tree on to a Flow judgment, including any abrupt
result, job trace or host quantifier required by that profile.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem class_elements :
    Classes.Elements.Pass mode src ↔
      Accepted sys s Classes.Elements.lexAll Classes.Elements.parse mode src
        (fun p => p.assertions ≠ [] ∧ Classes.ElementFlow.Success p) := by
  rw [accepted_iff, ← Classes.ElementFlow.pass_iff]
  rfl

theorem restricted_method :
    Classes.Restricted.Pass mode src ↔
      Accepted sys s Classes.Restricted.lexAll Classes.Restricted.parse mode src
        (fun p => Classes.RestrictedFlow.Success p mode) := by
  rw [accepted_iff, ← Classes.RestrictedFlow.pass_iff]
  rfl

theorem class_grammar {helpers} :
    Classes.Grammar.Pass helpers mode src ↔
      Accepted sys s Classes.Grammar.lexAll Classes.Grammar.parse mode src
        (fun p => Classes.GrammarFlow.Success p helpers) := by
  rw [accepted_iff, ← Classes.GrammarFlow.pass_iff]
  rfl

theorem temporal_invalid :
    TemporalInvalid.Pass mode src ↔
      Accepted sys s TemporalInvalid.lexAll TemporalInvalid.parse mode src
        (TemporalInvalidComposition.File mode) := by
  rw [accepted_iff, ← TemporalInvalidComposition.pass_iff]
  rfl

theorem temporal_builtin :
    TemporalBuiltin.Pass mode src ↔
      Accepted sys s TemporalBuiltin.lexAll TemporalBuiltin.parse mode src
        (TemporalBuiltinComposition.File mode) := by
  rw [accepted_iff, ← TemporalBuiltinComposition.pass_iff]
  rfl

theorem constructor_probe {library} :
    Constructors.Pass library mode src ↔
      Accepted sys s Arrow.lexAll Constructors.parse mode src
        (fun ss => ss ≠ [] ∧ ConstructorCheck.File library ss) := by
  rw [accepted_iff, ← ConstructorCheck.pass_iff]
  rfl

theorem method_constructor :
    MethodConstructors.Pass mode src ↔
      Accepted sys s Arrow.lexAll Constructors.parse mode src
        (fun ss => ss ≠ [] ∧ ConstructorCheck.File MethodConstructors.library ss) := by
  rw [accepted_iff, ← MethodConstructorComposition.pass_iff]
  rfl

theorem direct_constructor {library} :
    DirectConstructors.Pass library mode src ↔
      Accepted sys s Arrow.lexAll DirectConstructors.parse mode src
        (fun ss => ss ≠ [] ∧ DirectConstructorComposition.File library ss) := by
  rw [accepted_iff, ← DirectConstructorComposition.pass_iff]
  rfl

theorem temporal_new :
    TemporalNew.Pass mode src ↔
      Accepted sys s Arrow.lexAll TemporalNew.parse mode src
        TemporalNewComposition.File := by
  rw [accepted_iff, ← TemporalNewComposition.pass_iff]
  rfl

theorem async_class :
    AsyncElements.Pass mode src ↔
      Accepted sys s AsyncElements.lexAll AsyncElements.read mode src
        (fun p => ∃ final, AsyncElementsComposition.Execution p final) := by
  rw [← AsyncElementsComposition.pass_iff]
  exact execution

theorem async_for_write {helpers} :
    AsyncForWrite.Pass helpers mode src ↔
      Accepted sys s AsyncForWrite.lexAll AsyncForWrite.parse mode src
        (AsyncForWriteComposition.Success mode helpers) := by
  rw [accepted_iff, ← AsyncForWriteComposition.pass_iff]
  rfl

theorem async_params :
    AsyncParams.Pass mode src ↔
      Accepted sys s AsyncParams.lexAll AsyncParams.parse mode src
        AsyncParamsComposition.Success := by
  rw [accepted_iff, ← AsyncParamsComposition.pass_iff]
  rfl

theorem param_throw :
    AsyncParamThrow.Pass mode src ↔
      Accepted sys s AsyncParamThrow.lexAll AsyncParamThrow.parse mode src
        (fun p => ∃ e, AsyncParamsComposition.Thrown.Execution p e) := by
  rw [← AsyncParamsComposition.Thrown.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files

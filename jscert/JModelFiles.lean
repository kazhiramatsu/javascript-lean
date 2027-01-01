import JModelPipeline
import FlowCallbackVariants
import FlowCompletionFile
import FlowBindingAsyncFile
import FlowIterationFile
import FlowWriteFile
import FlowMetadataFile
import FlowDeleteReference
import FlowDeleteScriptFile
import FlowDeleteArguments
import FlowDeleteFinalFile
import FlowVariableFile
import FlowApplyFile

/-!
A source-bound continuation can use every final heap and trace result
of the forwarding, assignment, deletion, binding, callback and direct-eval profiles.
Here the parsing machine is
arbitrary. The execution witness uses the profile's own input realm.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem execution {T P H : Type} {lexer : String → JsProof.Result T} {parser : T → Option P}
    {fact : P → H → Prop} :
    (∃ ts p h, LexedWith lexer mode src ts ∧ parser ts = some p ∧ fact p h) ↔
      Accepted sys s lexer parser mode src (fun p => ∃ h, fact p h) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,h,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,h,ran⟩
  · rintro ⟨ts,p,lex,parsed,h,ran⟩
    exact ⟨ts,p,h,lex,parsed,ran⟩

theorem deletion :
    Delete.Pass mode src ↔
      Accepted sys s Delete.lexAll Delete.parse mode src
        (fun p => ∃ t, DeleteComposition.Reference.Accepted mode p t) := by
  rw [← DeleteComposition.Reference.pass_iff]
  exact execution

theorem ordinary_deletion :
    DeleteOrdinary.Pass mode src ↔
      Accepted sys s DeleteOrdinary.lexAll DeleteOrdinary.parse mode src
        (fun p => ∃ t, DeleteComposition.Ordinary.Accepted mode p t) := by
  rw [← DeleteComposition.Ordinary.pass_iff]
  exact execution

theorem delete_script :
    DeleteScript.Pass mode src ↔
      Accepted sys s DeleteScript.lexAll DeleteScript.parse mode src
        (fun p => ∃ t, DeleteComposition.Script.Accepted mode p t) := by
  rw [← DeleteComposition.Script.pass_iff]
  exact execution

theorem arguments_deletion :
    DeleteArgs.Pass mode src ↔
      Accepted sys s DeleteArgs.lexAll DeleteArgs.parse mode src
        (fun p => ∃ t, DeleteComposition.Arguments.Accepted mode p t) := by
  rw [← DeleteComposition.Arguments.pass_iff]
  exact execution

theorem delete_final :
    DeleteFinal.Pass mode src ↔
      Accepted sys s DeleteFinal.lexAll DeleteFinal.parse mode src
        (DeleteComposition.Final.Accepted mode) := by
  rw [← DeleteComposition.Final.pass_iff]
  exact accepted_iff.symm

theorem variables :
    AssignmentVariable.Pass mode src ↔
      Accepted sys s AssignmentVariable.lexAll AssignmentVariable.parse mode src
        (fun p => ∃ t, VariableComposition.Accepted mode p t) := by
  rw [← VariableComposition.pass_iff]
  exact execution

theorem apply_effects {dynamic : Bool} :
    ApplyEffects.Pass dynamic mode src ↔
      Accepted sys s ApplyEffects.lexAll ApplyEffects.parse mode src
        (fun p => ∃ t, p.restMode = dynamic ∧ p.requiresCompile = dynamic ∧
          ApplyComposition.Accepted mode p t) := by
  rw [← ApplyComposition.pass_iff]
  exact execution

theorem metadata :
    FunctionMetadata.Pass mode src ↔
      Accepted sys s FunctionMetadata.lexAll FunctionMetadata.parse mode src
        FunctionMetadataComposition.Success := by
  rw [accepted_iff,← FunctionMetadataComposition.pass_iff]
  rfl

theorem bindings {helpers} :
    Destructuring.Pass helpers mode src ↔
      Accepted sys s Destructuring.lexAll Destructuring.parse mode src
        (fun p => ∃ t, BindingComposition.Evaluates (BindingComposition.program helpers p)
          (Destructuring.entryState p) (.ok ()) t) := by
  rw [accepted_iff,← BindingComposition.pass_iff]
  constructor
  · rintro ⟨ts,p,t,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,t,ran⟩
  · rintro ⟨ts,p,lex,parsed,t,ran⟩
    exact ⟨ts,p,t,lex,parsed,ran⟩

theorem async_parameters {helpers} :
    AsyncBinding.Pass helpers mode src ↔
      Accepted sys s AsyncBinding.lexAll AsyncBinding.parse mode src
        (fun p => ∃ d, BindingLifecycle.Executes p helpers .normal
            AsyncBinding.history (AsyncBinding.reported d) ∧
          AsyncBinding.verdict .normal (AsyncBinding.reported d) = .complete) := by
  rw [accepted_iff,← BindingLifecycle.pass_iff]
  constructor
  · rintro ⟨ts,p,d,lex,parsed,ran,host⟩
    exact ⟨ts,p,lex,parsed,d,ran,host⟩
  · rintro ⟨ts,p,lex,parsed,d,ran,host⟩
    exact ⟨ts,p,d,lex,parsed,ran,host⟩

theorem assignments {helpers} :
    Destructuring.Write.Pass helpers mode src ↔
      Accepted sys s Destructuring.Write.lexAll Destructuring.Write.parse mode src
        (fun p => ∃ t, BindingComposition.Evaluates (AssignmentComposition.program mode helpers p)
          (Destructuring.Write.begin p) (.ok ()) t) := by
  rw [accepted_iff,← AssignmentComposition.pass_iff]
  constructor
  · rintro ⟨ts,p,t,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,t,ran⟩
  · rintro ⟨ts,p,lex,parsed,t,ran⟩
    exact ⟨ts,p,t,lex,parsed,ran⟩

theorem async_iterations {helpers} :
    AsyncForBinding.Pass helpers mode src ↔
      Accepted sys s AsyncForBinding.lexAll AsyncForBinding.parse mode src
        (fun p => ∃ start jobs final, IterationComposition.Executes p helpers start jobs final ∧
          AsyncForBinding.Accepted p final) := by
  rw [accepted_iff,← IterationComposition.pass_iff]
  constructor
  · rintro ⟨ts,p,u,js,t,lex,parsed,ran,ok⟩
    exact ⟨ts,p,lex,parsed,u,js,t,ran,ok⟩
  · rintro ⟨ts,p,lex,parsed,u,js,t,ran,ok⟩
    exact ⟨ts,p,u,js,t,lex,parsed,ran,ok⟩

theorem callbacks :
    CallbackScripts.Pass mode src ↔
      Accepted sys s CallbackScripts.lexAll CallbackScripts.parse mode src
        (fun ss => ss ≠ [] ∧ CallbackComposition.Complete ss) := by
  rw [accepted_iff]
  exact CallbackComposition.pass_iff.symm

theorem branches :
    BranchScripts.Pass mode src ↔
      Accepted sys s BranchScripts.lexAll BranchScripts.parse mode src
        (fun ss => ss ≠ [] ∧ ss.any BranchScripts.conditional = true ∧
          CallbackComposition.Complete ss) := by
  rw [accepted_iff]
  exact CallbackComposition.branch_iff.symm

theorem accessors :
    AccessorScripts.Pass mode src ↔
      ∃ a b, Accepted sys s (AccessorScan.lexCut a b) AccessorScripts.parse mode src
        (fun ss => ss.any AccessorScripts.defines = true ∧ CallbackComposition.Complete ss) := by
  rw [← CallbackComposition.accessors_iff]
  constructor
  · rintro ⟨a,b,rest⟩
    exact ⟨a,b,accepted_iff.mpr rest⟩
  · rintro ⟨a,b,rest⟩
    exact ⟨a,b,accepted_iff.mp rest⟩

theorem completions {α : Type} {d : Completions.Driver α} :
    Completions.Pass d mode src ↔
      Accepted sys s Completions.lexAll Completions.parse mode src
        (fun tests => ∃ os t, CompletionComposition.Evaluates d mode {} tests os t) := by
  rw [accepted_iff,← CompletionComposition.pass_iff]
  constructor
  · rintro ⟨ts,tests,os,t,lex,parsed,run⟩
    exact ⟨ts,tests,lex,parsed,os,t,run⟩
  · rintro ⟨ts,tests,lex,parsed,os,t,run⟩
    exact ⟨ts,tests,os,t,lex,parsed,run⟩

end JsProof.JSCert.Registered.Files

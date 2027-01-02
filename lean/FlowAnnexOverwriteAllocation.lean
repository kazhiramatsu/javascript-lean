import FlowAnnexPropertyGlobal
import Test262AnnexOverwriteEffect

/-!
Reserve the global object and perform NamedEvaluation on the
anonymous function used as the initial descriptor's value field.
Keep the original during declaration instantiation, then publish the
distinct block function. The two objects retain separate return code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexOverwriteComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (realm original replacement writable prepared installed)
open GeneratorMeta (num key str ascii)
open Values (Text)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t : State} {old result : Text} {v kind : V} {strict : Bool}


open AnnexEvalComposition (functions aliases aliases_eq executeBlock executeBlock_eq
  invoke invoke_eq)
open AnnexPropertyComposition (global define define_eq global_eq)

def anonymous (old : Text) : Code State V :=
  (functions.lift id (GeneratorMetaComposition.ordinary "value")).bind fun i =>
    .read fun s =>
      .write {s with returns := (i,.text old)::s.returns} (.done (.object i))

theorem anonymous_eq (old : Text) : effect (anonymous old) realm =
    some (original,AnnexOverwrite.anonymous old) := by
  rw [anonymous,sequence,lift_eq,GeneratorMetaComposition.ordinary_eq]
  rfl

def setup (old : Text) : Code State Unit :=
  global.bind fun _ => (anonymous old).bind (define writable)

theorem setup_eq (old : Text) : store (setup old) {} = some (AnnexOverwrite.first old) := by
  rw [setup,store_prefix (global_eq {}),store_continue (anonymous_eq old),define_eq]
  exact (AnnexOverwrite.before old).1

def prepare (form : Form) (old : Text) :=
  (setup old).bind fun _ => aliases .absent .global true form.declarations

theorem prepare_eq (form : Form) (old : Text) :
    store (prepare form old) {} = some (prepared form old) := by
  rw [prepare,store_prefix (setup_eq old),aliases_eq]
  exact (AnnexOverwrite.intact form old).1

theorem preserved (done : Trace (prepare form old) {} () s) :
    s.globals.own (key "f") = some (writable.data original) := by
  rw [Trace,store_trace,prepare_eq] at done
  cases done
  exact (AnnexOverwrite.intact form old).2

def publish (form : Form) (old result : Text) :=
  (prepare form old).bind fun _ => executeBlock .global ⟨form,.text result⟩

theorem publish_eq (form : Form) (old result : Text) :
    store (publish form old result) {} = some (installed form old result) := by
  rw [publish,store_prefix (prepare_eq form old),executeBlock_eq]
  exact AnnexOverwrite.published ..

theorem retained (done : Trace (publish form old result) {} () t) :
    t.globals.own (key "f") = some (writable.data replacement) ∧ original ≠ replacement ∧
      Trace (invoke original) t (.primitive (.text old)) t ∧
      Trace (invoke replacement) t (.primitive (.text result)) t := by
  rw [Trace,store_trace,publish_eq] at done
  cases done
  obtain ⟨slot,_,a,b⟩ := AnnexOverwrite.retained form old result
  rw [Trace,Trace,trace_iff,trace_iff,invoke_eq,invoke_eq,a,b]
  exact ⟨slot,(AnnexOverwrite.before old).2.2,rfl,rfl⟩

end JsProof.Test262.AnnexOverwriteComposition

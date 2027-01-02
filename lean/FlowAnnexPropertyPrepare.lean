import FlowAnnexPropertyGlobal
import Test262AnnexPropertyPrepare

/-!
Declaration order matters. Reserve the receiver, define any existing
own property, instantiate the evaluator's configurable bindings and
only then assign the self-reference exposed by the helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexPropertyComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (Flags globalId realm)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u : State} {v : V} {strict undo : Bool} {flags : Flags}


open AnnexProperty (Initial start first prepare Prepared self bound additional)
open AnnexEvalComposition (aliases aliases_eq)
variable {k : Initial}

def existing (k : Initial) :=
  global.bind fun _ => if k.prior then define k.flags k.value else .done ()

theorem existing_eq (k : Initial) :
    store (existing k) {} = start k := by
  rw [existing,store_prefix (global_eq {}),start]
  cases k.prior with
  | false => rfl
  | true => exact define_eq ..

theorem started (k : Initial) : Trace (existing k) {} () (first k) := by
  rw [Trace,store_trace,existing_eq,AnnexProperty.started]

def setup (k : Initial) (form : Form) :=
  (existing k).bind fun _ =>
    (aliases .absent .global true form.declarations).bind fun _ =>
      assignVariable (key "global") true self

theorem setup_eq (k : Initial) (form : Form) :
    store (setup k form) {} = prepare k form := by
  rw [setup,store_then,existing_eq,prepare]
  apply continue_eq
  intro s
  rw [store_then,aliases_eq]
  exact continue_eq (assignVariable_eq (key "global") true self)

theorem setup_iff : Trace (setup k form) {} () s ↔ Prepared k form s := by
  rw [Trace,store_trace,setup_eq,AnnexProperty.prepare_iff]

theorem slots (ran : Trace (setup k form) {} () s) :
    bound s ∧ s.globals.own (key "f") = some (k.flags.data k.value) ∧
      s.globals.own (key "_f") = additional form ∧ s.functions = realm.functions := by
  have out := setup_iff.mp ran
  exact ⟨out.reference,out.before,out.other,out.freshHeap⟩

end JsProof.Test262.AnnexPropertyComposition

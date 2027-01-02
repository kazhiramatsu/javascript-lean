import FlowAnnexPropertyGlobal
import Test262AnnexGlobalPrepare

/-!
A direct Script instantiates the block aliases at the outset.
In the nested host sequence, the first Script has already defined the
global property when the second Script performs that instantiation.
The Script cell for global is nonconfigurable in both sequences.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexGlobalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexProperty (Initial self view expectation afterProbe)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u z out : State} {v : V} {strict flag undo : Bool}
  {d : Flags} {b : Block} {k : Initial}


open AnnexPropertyComposition (assignVariable assignVariable_eq global global_eq define define_eq)
open AnnexEvalComposition (aliases aliases_eq)

def bindGlobal := assignVariable (key "global") false self

theorem bind_eq (s : State) : store bindGlobal s = AnnexGlobal.bindGlobal s :=
  assignVariable_eq ..

def setup (k : Initial) (form : Form) :=
  global.bind fun _ =>
    if k.prior then
      bindGlobal.bind fun _ => define (AnnexGlobal.flags k) k.value
    else
      (aliases .absent .global false form.declarations).bind fun _ => bindGlobal

theorem setup_eq (k : Initial) (form : Form) :
    store (setup k form) {} = AnnexGlobal.setup k form := by
  rw [setup,store_prefix (global_eq {}),AnnexGlobal.setup]
  cases k.prior with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact store_after (bind_eq _) (define_eq _ _)
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    exact store_after (aliases_eq ..) bind_eq

def activate (k : Initial) (form : Form) : Code State Unit :=
  if k.prior then aliases .absent .global false form.declarations else .done ()

theorem activate_eq (k : Initial) (form : Form) (s : State) :
    store (activate k form) s = AnnexGlobal.activate k form s := by
  rw [activate,AnnexGlobal.activate]
  cases k.prior with
  | true => exact aliases_eq .absent .global false form.declarations s
  | false => rfl

theorem ordered (a : Trace (setup k form) {} () s)
    (b : Trace (activate k form) s () t) : AnnexGlobal.Prepared k form s t := by
  rw [Trace,store_trace,setup_eq] at a
  rw [Trace,store_trace,activate_eq] at b
  exact AnnexGlobal.prepared a b

end JsProof.Test262.AnnexGlobalComposition

import FlowSeries
import FlowLinearStore
import JModelTemplateOrder
import JModelIsolatedRead
import Test262TemplateStepsObserve

/-!
A division term interpolates its operands, converts the rendered text
and performs its division chain. Array literals evaluate left to right
before allocation. The post-write heap supplies every comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateDivision
open Test262 Test262.TemplateSteps
open TemplateSteps.Division (Term Probe operand)
open GeneratorMeta (V Store)
open IsolatedRead
open Flow.Linear (Code effect store)
attribute [local congr] ModuleLogic.next ModuleLogic.transition

def literal (d : Values.Datum) : TemplateSubstitution.Part Unit V := .done (.normal (.primitive d))

theorem models : TemplateSubstitution.Models literal operand := fun _ _ => rfl

def term (t : Term) : Job V :=
  (sub ArrowBindings.initial (TemplateSubstitution.render numeric literal t.left)).bind fun
    | (.normal s,_) => (demand (NumericText.toNumber s)).bind fun x =>
      (demand (ArrowTemplate.divide x (t.divisor::t.rest))).bind fun n =>
        .done (.primitive (.number n))
    | _ => .blocked "failed interpolation"

theorem term_eq (q : Term) : extract (term q) = Division.term q := by
  rw [term,link,box,TemplateSubstitution.rendered models,Division.term]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨c,h⟩
  cases c with
  | normal s => simp only [link,asked,finish]; rfl
  | _ => rfl

def install (p : Probe) (h : Store) : Job Store :=
  (term p.left).bind fun x => match p.right with
  | none => demand (write h p.name x)
  | some t => (term t).bind fun y =>
    (demand (ArrowBindings.array h [x,y])).bind fun made =>
      demand (write made.2 p.name (.object made.1))

theorem install_eq (p : Probe) (h : Store) : extract (install p h) = Division.install h p := by
  rw [install,link,term_eq,Division.install]
  refine ModuleLogic.transition rfl ?_
  intro x
  cases p.right with
  | none => exact asked _
  | some t => simp only [link,asked,term_eq]

def verify (p : Probe) (h : Store) : Job Store :=
  (install p h).bind fun t =>
    (demand (Division.project t p)).bind fun got =>
      (demand (guard (Test262.Properties.same got p.expected) : Option Unit)).bind fun _ =>
        .done t

theorem verify_eq (p : Probe) (h : Store) : extract (verify p h) = Division.step h p := by
  simp only [verify,link,install_eq,asked,finish,Division.step]
  rfl

def check (p : Probe) : Code Store Unit :=
  .read fun h => (Flow.Linear.isolate () (verify p h)).bind fun r => .write r.1 (.done ())

theorem run_eq (ps : List Probe) (h : Store) :
    store (Flow.Series.compile check ps) h = Division.run h ps := by
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    rw [Flow.Series.compile,Flow.Linear.store_then,check,Flow.Linear.store_read,
      Flow.Linear.store_bind,Flow.Linear.isolate_eq,Division.run,← verify_eq,extract]
    cases effect (verify p h) () with
    | none => rfl
    | some pair => exact ih pair.1

end JsProof.JSCert.Registered.TemplateDivision

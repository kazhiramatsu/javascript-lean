import JModelTemplateRegistry
import JModelIsolatedRead
import Test262TemplateFlowNewRun

/-!
The tag is called at two different sites. The first allocation's
globals and heap feed the second. The caller compares saved references
and the cooked element only after construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateConstruct
open Test262 Test262.TemplateFlow
open TemplateFlow.New
open TemplateValues.Template (base)
open TemplateCache (assign global)
open TemplateRegistry (World issue)
open IsolatedRead
open Objects.Assign (indexKey)
attribute [local congr] ModuleLogic.next ModuleLogic.transition

def call (first : Bool) (p : New.Probe) (w : World) (g : Objects.Object) : Job New.Output :=
  (demand (guard (global g "tag" = some (Objects.Value.object tag.1)) : Option Unit)).bind fun _ =>
  (sub w (issue (site first) base [p.literal])).bind fun pair =>
  (demand (assign g "templateObject" (.object pair.1))).bind fun t =>
  (demand (guard (global t "Constructor" = some (Objects.Value.object ctor.1)) : Option Unit)).bind
    fun _ =>
  (demand (make pair.2.heap t (want p.argument))).bind fun r =>
  (demand (assign r.globals "instance" (.object r.id))).bind fun vars =>
  (demand (guard (global vars "instance" = some (Objects.Value.object r.id)) : Option Unit)).bind
    fun _ =>
  (demand (verify first r)).bind fun _ =>
  (demand (guard (global vars "templateObject" = some (Objects.Value.object pair.1)) :
    Option Unit)).bind fun _ =>
  (demand (guard (ArrowBindings.property r.after (.object pair.1) (indexKey 0) =
    some (Objects.Value.primitive (.text p.expected))) : Option Unit)).bind fun _ =>
  (demand (guard (global vars "arg" = some (want p.observed)) : Option Unit)).bind fun _ =>
    .done ⟨pair.1,pair.2,t,r,vars⟩

theorem call_eq (first : Bool) (p : New.Probe) (w : World) (g : Objects.Object) :
    extract (call first p w g) = New.call first p w g := by
  rw [call,demand_link,New.call]
  refine ModuleLogic.transition rfl ?_
  intro _
  rw [link,box,TemplateRegistry.effect_eq]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨i,u⟩
  simp only [link,asked,finish]
  rfl

def pair (p : New.Program) : Job Unit :=
  (demand setup).bind fun g =>
  (call true p.left initial g).bind fun a =>
  (call false p.right a.after a.vars).bind fun _ =>
  .done ()

theorem pair_eq (p : New.Program) : extract (pair p) = New.execute p := by
  simp only [pair,New.execute,link,asked,call_eq,finish]
  rfl

end JsProof.JSCert.Registered.TemplateConstruct

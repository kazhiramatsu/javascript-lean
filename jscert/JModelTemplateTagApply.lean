import JModelTemplateArguments
import JModelTemplateRegistry
import JModelIsolatedRead
import Test262TemplateTags

/-!
Build the uncoerced argument vector after the template pointer. The
second tag invocation sees the globals and heap left by the first.
Both calls check the explicit arity and the count after increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateTagApply
open Test262 Test262.TemplateTags
open TemplateTags.Arguments
open TemplateRegistry (World)
open IsolatedRead
open AsyncMachine (Ends)
attribute [local congr] ModuleLogic.next ModuleLogic.transition

def term (env : TemplateTags.Environment) (x : Term) :
    TemplateSubstitution.Part Unit GeneratorMeta.V :=
  .action (TemplateTags.evaluate env x) "tag substitution"

theorem model (env : TemplateTags.Environment) :
    TemplateSubstitution.Models (term env) (TemplateTags.evaluate env) :=
  fun _ _ => Flow.Linear.action _ _ _

def apply (env : TemplateTags.Environment) (w : World) (n : Nat) (l : TemplateTags.Code) :
    Job Application :=
  (sub w (TemplateRegistry.issue (TemplateTags.site n) TemplateValues.Template.base l.parts)).bind
    fun issued =>
      (sub issued.2.heap (TemplateArguments.arguments (term env) l.rest)).bind fun observed =>
      .done ⟨issued.1,observed.1,issued.2⟩

theorem apply_eq (env : TemplateTags.Environment) (w : World) (n : Nat)
    (l : TemplateTags.Code) :
    extract (apply env w n l) = applyTag env w n l := by
  rw [apply,link,box,TemplateRegistry.effect_eq,applyTag]
  refine ModuleLogic.transition rfl ?_
  intro issued
  rw [link,box,TemplateArguments.collected (model _)]
  rfl

theorem applied {env : TemplateTags.Environment} {w : World} {n : Nat}
    {l : TemplateTags.Code} {a : Application} (good : TemplateCache.Coherent w) :
    Ends (apply env w n l) () a () ↔ Applied env w n l a := by
  rw [trace,apply_eq,apply_iff good]

def pass (p : Arguments.Script) (g : Objects.Object) (w : World) (many : Bool)
    (q : Arguments.Probe) : Job Arguments.End :=
  (demand (reset g)).bind fun s =>
  (apply (env p s) (target w q many).2 (index many) q.code).bind fun a =>
  (demand (increment s)).bind fun t =>
  (demand (inspect many t p a)).bind fun _ =>
  (demand (arityAndCalls t q a)).bind fun _ =>
    .done ⟨a,t⟩

theorem pass_eq (p : Arguments.Script) (g : Objects.Object) (w : World)
    (many : Bool) (q : Arguments.Probe) :
    extract (pass p g w many q) = Arguments.run p g w many q := by
  simp only [pass,Arguments.run,link,asked,apply_eq,finish]
  rfl

def script (p : Arguments.Script) : Job Unit :=
  (demand (beginScript p)).bind fun g =>
  (pass p g initial false p.simple).bind fun a =>
  (pass p a.vars a.tag.after true p.many).bind fun _ => .done ()

theorem both {p : Arguments.Script} : Ends (script p) () () () ↔ Arguments.Observed p := by
  rw [trace,← both_iff]
  simp only [script,runBoth,link,asked,pass_eq,finish]
  rfl

end JsProof.JSCert.Registered.TemplateTagApply

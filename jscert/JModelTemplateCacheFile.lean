import JModelTemplateInvocation
import Test262TemplateCache

/-!
Two capture transactions linked by the saved globals. The second
call takes its world from reentry and its literal from the program's
actual compilation path. Site identity and raw array identity follow
from that execution, without input constraints on the expected answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateCacheFile
open Test262 Test262.TemplateCache
open TemplateValues.Template (Site base)
open TemplateRegistry (World)
open IsolatedRead
open AsyncMachine (Ends)
attribute [local congr] ModuleLogic.next ModuleLogic.transition

def capture (tag : Objects.ObjectId) (g : Objects.Object) (w : World) (localArgs : Bool)
    (k : Site) (l : Invoke.Code) : Job Capture :=
  (demand (guard (global g "tag" = some (Objects.Value.object tag)) : Option Unit)).bind fun _ =>
  (TemplateInvocation.invoke w k base l (environment localArgs g tag)).bind fun r =>
  (demand (assign g "previousObject" (.object r.pointer))).bind fun after =>
  (demand (guard (global after "previousObject" = some (Objects.Value.object r.pointer)) :
    Option Unit)).bind fun _ => .done ⟨r,after⟩

theorem capture_eq (tag : Objects.ObjectId) (g : Objects.Object) (w : World) (localArgs : Bool)
    (k : Site) (l : Invoke.Code) :
    extract (capture tag g w localArgs k l) = TemplateCache.capture tag g w localArgs k l := by
  simp only [capture,TemplateCache.capture,link,asked,TemplateInvocation.invoke_eq,finish]
  rfl

def program (p : TemplateCache.Program) : Job Trial :=
  (demand (prepare p)).bind fun s =>
  (capture s.tag s.global (s.enter p.caller) false original p.body).bind fun first =>
  (demand (save p.nonNullChecks first.after)).bind fun middle =>
  (demand p.following).bind fun l =>
  (capture s.tag middle (p.reenter first.call.world) p.later.usesFormals
    p.later.location l).bind fun second =>
  (demand (TemplateCache.compare p second.after first.call.pointer)).bind fun _ =>
  .done ⟨s,first,middle,l,second⟩

theorem program_eq (p : TemplateCache.Program) :
    extract (program p) = TemplateCache.execute p := by
  simp only [program,TemplateCache.execute,link,asked,capture_eq,finish]
  rfl

theorem observed (strict : Bool) {p : TemplateCache.Program} {r : Trial} :
    Ends (program p) () r () ↔ Observed strict p r := by
  rw [trace,program_eq,execute_iff]
  exact ⟨fun done => done.observed strict,Observed.ran⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {dynamic strict : Bool} {src : String} :
    TemplateCache.Pass dynamic strict src ↔
      Accepted sys s TemplateCache.lex (TemplateCache.parse dynamic) strict src
        (fun p => ∃ r, Ends (program p) () r ()) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,x,d⟩ => ⟨ts,p,h,r,x,(observed strict).mpr d⟩,
    fun ⟨ts,p,h,r,x,d⟩ => ⟨ts,p,h,r,x,(observed strict).mp d⟩⟩

end JsProof.JSCert.Registered.TemplateCacheFile

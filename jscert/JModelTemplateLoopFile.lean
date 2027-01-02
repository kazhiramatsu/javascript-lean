import JModelTemplateInvocation
import Test262TemplateCacheLoop

/-!
The second iteration starts at the first push's post-state. A dynamic
program makes two such visits per evaluation, entering a fresh closure
and changing the compilation key before each inner pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateLoopFile
open Test262 Test262.TemplateCacheLoop
open TemplateValues.Template (base)
open TemplateCache.Invoke (Code)
open TemplateRegistry (World)
open IsolatedRead
open AsyncMachine (Ends)

def visit (l : Code) (outer : Option Nat) (inner : Nat) (w : World) : Job Event :=
  (TemplateInvocation.invoke w (site outer) base l (env outer inner)).bind fun r =>
  (demand (Objects.Iteration.Append.push r.world.heap target [.object r.pointer])).bind fun t =>
    .done ⟨r,t⟩

theorem visit_eq (l : Code) (outer : Option Nat) (inner : Nat) (w : World) :
    extract (visit l outer inner w) = TemplateCacheLoop.visit l outer inner w := by
  rw [visit,link,TemplateInvocation.invoke_eq,TemplateCacheLoop.visit]
  refine ModuleLogic.transition rfl ?_
  intro r
  rw [demand_link]; rfl

def pair {A : Type} (step : Nat → World → Job A) (after : A → World) (w : World) : Job (A × A) :=
  (step 0 w).bind fun a => (step 1 (after a)).bind fun b => .done (a,b)

theorem pair_eq {A : Type} {step : Nat → World → Job A} {f : Nat → World → Option A}
    (ok : ∀ n w, extract (step n w) = f n w) (after : A → World) (w : World) :
    extract (pair step after w) = twice f after w := by
  rw [pair,link,ok,twice]
  refine ModuleLogic.transition rfl ?_
  intro a
  rw [link,ok]; rfl

def row (l : Code) (outer : Option Nat) := pair (visit l outer) Event.after

def nested (l : Code) := pair (fun a w => row l (some a) (entered w)) done

theorem row_eq (l : Code) (outer : Option Nat) (w : World) :
    extract (row l outer w) = TemplateCacheLoop.row l outer w :=
  pair_eq (visit_eq l outer) _ _

theorem nested_eq (l : Code) (w : World) :
    extract (nested l w) = TemplateCacheLoop.outer l w :=
  pair_eq (f := again l) (fun a u => row_eq l (some a) (entered u)) done w

def check : TemplateCacheLoop.Program → Job Bool
  | .ordinary l qs => (row l none initial).bind fun r => .done (inspect (done r).heap (two r) qs)
  | .dynamic s qs =>
    (demand (TemplateCache.scriptText Read.inner s)).bind fun l =>
    (nested l initial).bind fun rows => .done (inspect (done rows.2).heap (four rows) qs)

theorem check_eq (p : TemplateCacheLoop.Program) : extract (check p) = execute p := by
  cases p with
  | ordinary => rw [check,link,row_eq,execute]; rfl
  | dynamic =>
    rw [check,demand_link,execute]
    refine ModuleLogic.transition rfl ?_
    intro l
    rw [link,nested_eq]; rfl

theorem observed (strict : Bool) {p : TemplateCacheLoop.Program} :
    Ends (check p) () true () ↔ Effects strict p := by
  rw [trace,check_eq,← TemplateCacheLoop.check_iff strict,TemplateCacheLoop.check,decide_eq_true_eq]

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {dynamic strict : Bool} {src : String} :
    TemplateCacheLoop.Pass dynamic strict src ↔
      Accepted sys s TemplateCacheLoop.lex (TemplateCacheLoop.parse dynamic) strict src
        (fun p => Ends (check p) () true ()) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,(observed strict).mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,(observed strict).mp d⟩⟩

end JsProof.JSCert.Registered.TemplateLoopFile

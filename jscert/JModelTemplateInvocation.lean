import JModelTemplateArguments
import JModelTemplateRegistry
import JModelIsolatedRead
import Test262TemplateCacheInvoke

/-!
Shared literal and named arguments. GetTemplateObject precedes every
substitution. A resolved operand is a data binding, so evaluating the
sequence preserves the heap returned by the registry transaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateInvocation
open Test262 Test262.TemplateCache
open Invoke (Code Arg Env)
open TemplateValues (Segment)
open TemplateValues.Template (Site)
open GeneratorMeta (V Store)
open TemplateRegistry (World issue)
open Flow.Linear (effect)
open IsolatedRead
open AsyncMachine (Ends)

def resolve (env : Invoke.Env) (x : Arg) : TemplateSubstitution.Part Unit V :=
  Flow.Linear.fetch (Invoke.lookup env x) (fun v => .done (.normal v))

theorem values (env : Invoke.Env) (xs : List (Arg × Segment)) (h : Store) :
    effect (TemplateArguments.arguments (resolve env) xs) h =
      (Invoke.values env xs).map (fun vs => (vs,h)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x,s⟩ := a
    rw [TemplateArguments.arguments,Flow.Linear.sequence,resolve,Flow.Linear.lookup,Invoke.values]
    cases Invoke.lookup env x with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,Option.bind,effect]
      rw [Flow.Linear.sequence,ih]
      cases Invoke.values env xs <;> rfl

def invoke (w : World) (site : Site) (base : Objects.ObjectId) (l : Code) (env : Invoke.Env) :
    Job Invoke.Result :=
  (sub w (issue site base l.parts)).bind fun issued =>
  (sub issued.2.heap (TemplateArguments.arguments (resolve env) l.rest)).bind fun done =>
  .done ⟨issued.1,done.1,{issued.2 with heap := done.2}⟩

theorem invoke_eq (w : World) (site : Site) (base : Objects.ObjectId) (l : Code) (env : Invoke.Env) :
    extract (invoke w site base l env) = Invoke.invoke w site base l env := by
  rw [invoke,link,box,TemplateRegistry.effect_eq,Invoke.invoke]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨i,u⟩
  rw [link,box,values]
  cases Invoke.values env l.rest <;> rfl

theorem called {w : World} {k : Site} {base : Objects.ObjectId} {l : Code} {env : Invoke.Env}
    {r : Invoke.Result} (coherent : Coherent w) :
    Ends (invoke w k base l env) () r () ↔ Invoke.Called w k base l env r := by
  rw [trace,invoke_eq,Invoke.invoke_iff coherent]

end JsProof.JSCert.Registered.TemplateInvocation

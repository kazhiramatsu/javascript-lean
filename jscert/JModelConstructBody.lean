import JModelConstructSyntax

/-!
Run the installed function with a fresh parameter environment.
Simple duplicate names take their last value. Indexed arguments retain
the original actual list even when a parameter is missing or shadowed.
The supported non-strict body receives the realm's global this.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.FunctionMaker
open Test262 Test262.DynamicFunction
open Objects.DynamicFunction (Ordered Prepared separate)
open OrderedActions (chain)
open Flow (Runs)
open Flow.Linear (effect machine fetch fetching insist insisting)
variable {s t u z : Trace} {a b v : Item} {e y : Scalar} {m : Method} {x : String}
  {args : List Argument} {builder : Builder} {r : Creation} {f : DynamicFunction.Code}
  {actuals : List Item} {out : Returned} {src : Objects.DynamicFunction.Source}

def execute (f : DynamicFunction.Code) (actuals : List Item) : RunResult Returned :=
  match bindThis f with
  | some (.object receiver,_) =>
    match f.body with
    | .implicit => .done (.ok (.value missing))
    | .constant v => .done (.ok (.value (.primitive v)))
    | .current => .done (.ok (.global receiver))
    | .argument i => .done (.ok (.value (getArg i actuals)))
    | .sum x xs =>
      let env := parameters [] f.formals actuals
      fetch (env.lookup x) fun left =>
      chain (fold (fun _ => env) (xs.map Atom.name) left) fun v => .done (.ok (.value v))
  | _ => .blocked "the function has no ordinary this binding"

theorem execute_eq (f : DynamicFunction.Code) (vs : List Item) (s : Trace) :
    effect (execute f vs) s = DynamicFunction.execute f s vs := by
  rw [execute,DynamicFunction.execute,caller_global]
  dsimp only
  cases f.body with
  | implicit | constant | current | argument => rfl
  | sum name rest =>
    dsimp only
    rw [Flow.Linear.lookup]
    apply ModuleLogic.transition rfl
    intro left
    rw [chain,Flow.Linear.sequence,combined]
    apply ModuleLogic.transition rfl
    rintro ⟨reply,t⟩
    cases reply <;> rfl

def call (f : DynamicFunction.Code) (args : List Argument) : RunResult Returned :=
  chain (visit args) (execute f)

theorem call_eq (f : DynamicFunction.Code) (args : List Argument) (s : Trace) :
    effect (call f args) s = DynamicFunction.invoke f s args := by
  rw [call,chain,Flow.Linear.sequence,visit,OrderedActions.effect_eq eval_eq,DynamicFunction.invoke]
  apply ModuleLogic.transition rfl
  rintro ⟨reply,t⟩
  cases reply with
  | abrupt => rfl
  | ok vs => exact execute_eq f vs t

theorem called :
    Runs machine (call f args) s (.ok out) t ↔ Called f s args out t := by
  rw [Flow.Linear.runs_iff,call_eq,invoke_iff]

theorem this_global (body : f.body = .current) :
    Runs machine (call f args) s (.ok out) t ↔
    ∃ vs, Runs machine (visit args) s (.ok vs) t ∧ out = .global globalId := by
  rw [call,OrderedActions.success]
  constructor
  · rintro ⟨vs,u,first,rest⟩
    rw [execute,caller_global,body] at rest
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp rest
    cases eq
    exact ⟨_,first,rfl⟩
  · rintro ⟨vs,first,rfl⟩
    refine ⟨_,_,first,?_⟩
    rw [execute,caller_global,body]
    exact .done

theorem duplicate (formals : f.formals = [x,x]) (sum : f.body = .sum x []) :
    Runs machine (execute f [a,b]) s (.ok (.value b)) s := by
  rw [execute,caller_global]
  dsimp only
  rw [sum]
  dsimp only
  rw [formals,last_binding]
  exact .done

theorem original_first (get : f.body = .argument 0) :
    Runs machine (execute f (a::actuals)) s (.ok (.value a)) s := by
  rw [execute,caller_global,get]
  exact .done

end JsProof.JSCert.Registered.FunctionMaker

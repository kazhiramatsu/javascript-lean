import FlowCallArgumentsBinding

/-!
The default expression reads its own arguments object and writes the
global snapshot before entering the body environment. The body-local
arguments binding can be a function or undefined. Neither choice may
change the saved reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Objects.Assign (indexKey lengthKey)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open CallArguments (Mode State Store make count readKey readAt start)
variable {A B S : Type} {s t u : State} {h g : Store}
  {strict : Bool} {p : CallArguments.Program}

open CallArguments.BindingScope (Activation Context install ordinary formal prior Captured)

def capture (strict func : Bool) : Code Activation Captured :=
  (installFrame strict ⟨false,true,func,!func⟩ [] []).bind fun _ => .read fun s =>
    fetch s.arguments fun actuals => binding.bind fun v =>
      (isolate (VariableGlobal.global "args")
        (FunctionResolutionComposition.write (.name "args") v)).bind fun result =>
        let params := s.frame.assign "x" v
        let body := (enter strict [] [] params.localNames).assign "arguments"
          (if func then .object 5 else .undef)
        .done ⟨result.2,params,body,actuals⟩

def defaultFrame (strict func : Bool) := install strict ⟨false,true,func,!func⟩ [] []

theorem capture_eq (strict func a) :
    effect (capture strict func) a =
      (CallArguments.BindingScope.initializeDefault strict func).map
        (fun c => (c,defaultFrame strict func)) := by
  rw [capture,resume,install_eq,some_bind,effect]
  cases strict <;> cases func <;> rfl

def snapshot (strict func : Bool) : Code (Option Captured) (List V) :=
  (isolate blank (capture strict func)).bind fun z =>
  .write (some z.1) (.read fun stored => fetch stored fun s =>
    fetch (CallArguments.BindingScope.saved s) fun
    | .object 1 => (atHeap s.args lengthKey).bind fun n => .done [str "object",n]
    | _ => .blocked "saved value must point to the arguments object")

theorem snapshot_eq (strict func expected n) :
    view (snapshot strict func) none = CallArguments.execute strict (.snapshot func expected n) := by
  obtain ⟨c,init,saved,_,_,_,_,len⟩ := CallArguments.BindingScope.snapshot strict func
  rw [snapshot,after,isolate_eq,capture_eq,init,Option.map_some,Option.map_some,some_bind,
    view,effect,effect,← view,CallArguments.execute,init,some_bind]
  dsimp only [fetch]
  rw [saved]
  change view ((atHeap c.args lengthKey).bind _) _ = _
  rw [peeking (atHeap_eq ..)]
  change (count c.args >>= _) = _
  rw [len]; rfl

theorem captured_args (strict func) :
    ∃ s, Trace (snapshot strict func) none [str "object",num 0] (some s) ∧
      CallArguments.BindingScope.saved s = some (.object 1) ∧
      s.parameters.get "arguments" = some (.object 1) ∧
      s.localBody.get "x" = some (.object 1) ∧
      s.localBody.get "arguments" = some (if func then .object 5 else .undef) ∧ s.args = make true [] := by
  obtain ⟨s,init,saved,params,x,body,args,len⟩ := CallArguments.BindingScope.snapshot strict func
  refine ⟨s,?_,saved,params,x,body,args⟩
  rw [Trace,trace_iff,snapshot,sequence,isolate_eq,capture_eq,init,Option.map_some,Option.map_some,
    some_bind,effect,effect]
  dsimp only [fetch]
  rw [saved]
  change effect ((atHeap s.args lengthKey).bind _) _ = _
  rw [accessing (atHeap_eq ..)]
  change (count s.args >>= _) = _
  rw [len]; rfl

end JsProof.Test262.CallArgumentsComposition

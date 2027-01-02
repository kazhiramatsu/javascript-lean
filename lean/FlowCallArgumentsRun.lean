import FlowCallArgumentsLoop
import FlowCallArgumentsIndex
import FlowCallArgumentsSnapshot
import FlowCallArgumentsCalls

/-!
The case determines which state is retained for a caller. In particular,
index deletion exposes the map, the loop exposes its counters, and a
default expression exposes the argument snapshot before the body.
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

open CallArguments.Loop (Progress input)
open CallArguments.BindingScope (Activation Captured)
abbrev Script := CallArguments.Program

def run (strict : Bool) : Script → CasePlan (List V)
  | .localBinding ask a b x y => ⟨Activation,blank,deleteBinding strict ask (input a b x y)⟩
  | .loop all a b x y =>
    let xs := input a b x y
    ⟨Progress,initial strict all xs,loop all xs⟩
  | .dropped v replacement restored _ =>
    ⟨State,start strict (num v),dropIndex replacement restored⟩
  | .formalValue n _ => ⟨Activation,blank,formalValue n⟩
  | .localWrite x a b c => ⟨Activation,blank,overwrite (string x) [num a,num b,num c] false⟩
  | .early x a b c _ => ⟨Activation,blank,overwrite (string x) [num a,num b,num c] true⟩
  | .twoCalls x y .. => ⟨Activation,blank,two x y⟩
  | .outer x y => ⟨Activation,blank,outer x y⟩
  | .length three a b c x y _ _ zero => ⟨Unit,(),lengths strict three a b c x y zero⟩
  | .snapshot func .. => ⟨Option Captured,none,snapshot strict func⟩
  | .whitespace => ⟨FunctionReturn.World,FunctionNew.base {},emptyCalls strict⟩
  | .declaration d => ⟨Declarations,starting,observe strict d⟩
  | .parameterEval _ => ⟨Declarations,starting,paramCall strict (.object 7)⟩

theorem run_eq (strict p) : (run strict p).view = CallArguments.execute strict p := by
  cases p with
  | localBinding => exact deleteBinding_eq ..
  | loop => exact loop_eq ..
  | dropped => exact drop_eq ..
  | formalValue => exact formal_eq ..
  | localWrite => exact overwrite_eq ..
  | early => exact overwrite_eq ..
  | twoCalls => exact two_eq ..
  | outer => exact outer_eq ..
  | length => exact lengths_eq ..
  | snapshot => exact snapshot_eq ..
  | whitespace => exact calls_eq ..
  | declaration => exact observe_eq ..
  | parameterEval => exact param_eq ..

theorem run_iff {xs} :
    (∃ t, (run strict p).Trace xs t) ↔ CallArguments.execute strict p = some xs := by
  rw [view_iff,run_eq]

theorem continuation {k : List V → Code (run strict p).Storage A}
    {a : A} {t : (run strict p).Storage} (mode : p.mode.includes strict = true) :
    Trace ((run strict p).program.bind k) (run strict p).initial a t ↔
      ∃ u, (run strict p).Trace p.actual u ∧ Trace (k p.actual) u a t :=
  FunctionResolutionComposition.follows (p := run strict p)
    ((run_eq strict p).trans (CallArguments.runs strict p mode))

end JsProof.Test262.CallArgumentsComposition

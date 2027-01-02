import FlowFunctionResolutionLast
import FlowCallArgumentsNames

/-!
Line-separated empty function declarations. Each declaration reserves a
new pair, registers the body, and creates its global. All four calls are
resolved from that same final registry.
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

open FunctionReturn (World)
open FunctionReturnComposition (declare declare_eq)
open FunctionResolutionComposition (call call_eq resolve resolve_eq)
open CallArguments.Names (built)

def add (strict : Bool) (name : String) : Code World Unit :=
  (FunctionReturnComposition.declare name ⟨.constant .undef,strict,[]⟩).bind fun i => .read fun t =>
    .write {t with extra := {t.extra with globals := FunctionAlias.Copy.createGlobal t.extra.globals name (.object i)}} (.done ())

theorem add_eq (strict name h) :
    store (add strict name) h = some (CallArguments.Names.add strict h name) := rfl

def build (strict : Bool) :=
  (add strict "x").bind fun _ => (add strict "y").bind fun _ =>
    (add strict "z").bind fun _ => add strict "w"

theorem build_eq (strict) : store (build strict) (FunctionNew.base {}) = some (built strict) := rfl

def emptyCalls (strict : Bool) : Code World (List V) :=
  (build strict).bind fun _ => (call "x").bind fun x => (call "y").bind fun y =>
    (call "z").bind fun z => (call "w").bind fun w => .done [x,y,z,w]

theorem calls_eq (strict) :
    view (emptyCalls strict) (FunctionNew.base {}) = CallArguments.Names.emptyCalls strict := by
  rw [emptyCalls,next,build_eq,some_bind,CallArguments.Names.emptyCalls]
  dsimp only
  repeat (rw [peeking (call_eq ..)]; apply continue_eq; intro)
  rfl

theorem distinct (strict) :
    let h := built strict
    Trace (build strict) (FunctionNew.base {}) () h ∧ Trace (resolve "x") h 5 h ∧
      Trace (resolve "y") h 7 h ∧ Trace (resolve "z") h 9 h ∧ Trace (resolve "w") h 11 h := by
  obtain ⟨_,x,y,z,w⟩ := CallArguments.Names.separates strict
  refine ⟨store_trace.mpr (build_eq _),?_,?_,?_,?_⟩
  · rw [Trace,trace_iff,resolve_eq,x];rfl
  · rw [Trace,trace_iff,resolve_eq,y];rfl
  · rw [Trace,trace_iff,resolve_eq,z];rfl
  · rw [Trace,trace_iff,resolve_eq,w];rfl

end JsProof.Test262.CallArgumentsComposition

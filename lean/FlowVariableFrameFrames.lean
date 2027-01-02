import FlowVariableFrameScope

/-!
The first invocation shadows the initial value. The second changes
the enclosing cell. Both observation lists are generated from the
actual reads and the final global assignment uses the returned value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableFrameComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open Values (Text)
open GeneratorMeta (V key ascii num flag truth)
open VariableFrame (x y z other stringValue conditional Choices Pair Round Chain Selection)
open FunctionResolutionComposition (fill fill_eq self self_eq accessing)
open EvalObject (put put_eq)
variable {p : VariableFrame.Program} {strict : Bool} {g t : Object} {v : V}

open VariableFrame (mutable)

def round (strict declares : Bool) (r : Round) :=
  level strict declares (stringValue r.first) (stringValue r.shared) (stringValue r.hidden)

def levels (strict : Bool) (p : Pair) : Code Chain (List V × V) :=
  (round strict true p.first).bind fun a => get.bind fun b =>
    (round strict false p.second).bind fun c => get.bind fun d => .done ([a,b,c,d],d)

def source (p : Pair) := [mutable (stringValue p.initial)]

theorem levels_eq (strict p) :
    effect (levels strict p) (source p) =
      some ((VariableFrame.actual p,stringValue p.second.shared),
        [mutable (stringValue p.second.shared)]) := by
  rw [levels,round,round,source,sequence,trace_iff.mp (local_returns ..)]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,get_eq]
  change effect ((level strict false _ _ _).bind _) _ = _
  rw [sequence,trace_iff.mp (shared_returns ..)]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,get_eq]
  rfl

def frames (strict : Bool) (p : Pair) : Code Object Unit :=
  (fill false [key "__var"]).bind fun _ =>
    (put (key "__var") (stringValue p.initial)).bind fun _ =>
      (isolate (source p) (levels strict p)).bind fun pair =>
        require (pair.1.1 = VariableFrame.probes p) <| put (key "__var") pair.1.2

theorem frames_eq (strict p) : store (frames strict p) {} = VariableFrame.runFrames strict p := by
  rw [frames,store_prefix (fill_eq ..),VariableFrame.runFrames]
  apply store_after (put_eq ..)
  intro g
  rw [store_bind,isolate_eq,levels_eq,VariableFrame.level_trace]
  dsimp only [Bind.bind,Option.bind,Option.map]
  rw [store_require]
  exact continue_eq (fun _ => put_eq ..)

end JsProof.Test262.VariableFrameComposition

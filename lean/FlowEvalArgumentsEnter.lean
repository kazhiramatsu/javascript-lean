import FlowEvalArgumentsOrder
import FlowLinearOptional

/-!
Run the direct eval transfer on the first argument only, after all argument effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects.CallSequence (Argument)
open EvalArguments (Answer)
variable {S P : Type} {s t u : Objects.Heap S} {pre vs : List V}
  {args tail : List (Argument S)} {out : Objects.Completion (List V)}
  {strings strict : Bool}

def enter (e : EvalResult.Engine P (Objects.Heap S)) (emit : EvalTransfer.Compiler P (Objects.Heap S))
    (strings strict : Bool) (inputs : List (Arg S)) : Code (Objects.Heap S) Answer :=
  (collect [] inputs).bind fun
    | .typeError => .done .typeError
    | .throwValue err => .done (.evaluated (.thrown err))
    | .normal [] => .done (.evaluated (.normal .undef))
    | .normal (v::_) =>
      (EvalTransfer.perform e emit strings ⟨strict,true⟩ v).bind fun answer =>
        .done (.evaluated answer)

variable {e : EvalResult.Engine P (Objects.Heap S)}
  {emit : EvalTransfer.Compiler P (Objects.Heap S)} {result : Answer} {xs : List (Arg S)}

theorem enter_eq (ok : Models xs args) (modeled : EvalTransfer.Models e emit) (strings strict s) :
    effect (enter e emit strings strict xs) s = EvalArguments.beginEval e strings strict s args := by
  rw [enter,sequence,collect_eq ok,EvalArguments.beginEval]
  apply continue_eq
  rintro ⟨answer,h⟩
  cases answer with
  | typeError | throwValue => rfl
  | normal values =>
    cases values with
    | nil => rfl
    | cons x rest =>
      dsimp only
      rw [sequence,EvalTransfer.perform_eq modeled]
      rfl

theorem enter_iff (ok : Models xs args) (modeled : EvalTransfer.Models e emit) :
    Trace (enter e emit strings strict xs) s result t ↔
      EvalArguments.Entered e strings strict s args result t := by
  rw [Trace,trace_iff,enter_eq ok modeled,EvalArguments.beginEval_iff]

theorem no_values (first : Trace (collect [] xs) s (.normal []) t) :
    Trace (enter e emit strings strict xs) s (.evaluated (.normal .undef)) t :=
  bind_iff.mpr ⟨_,_,first,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem raised {err} (first : Trace (collect [] xs) s (.throwValue err) t) (ys) :
    Trace (enter e emit strings strict (xs ++ ys)) s (.evaluated (.thrown err)) t :=
  bind_iff.mpr ⟨_,_,bypass first ys,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem direct {arg c} (first : Trace (collect [] xs) s (.normal (arg::vs)) u)
    (ran : Trace (EvalTransfer.perform e emit strings ⟨strict,true⟩ arg) u c t) :
    Trace (enter e emit strings strict xs) s (.evaluated c) t :=
  bind_iff.mpr ⟨_,_,first,bind_iff.mpr ⟨_,_,ran,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.Test262.EvalArgumentsComposition

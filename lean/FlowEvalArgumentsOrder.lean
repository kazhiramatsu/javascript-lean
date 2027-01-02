import FlowEvalTransfer
import Test262EvalArgumentsEnter

/-!
Stateful argument-list evaluation, shared between the direct eval
entry and ordinary calls. A spread supplies zero or more items. The
left prefix is retained for the next argument, unless it throws.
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

abbrev Arg (S : Type) := Code (Objects.Heap S) (Objects.Completion (List V))

inductive Models : List (Arg S) → List (Argument S) → Prop
  | nil : Models [] []
  | cons {x : Arg S} {a : Argument S} {xs as} (implemented : ∀ s, effect x s = a s)
      (more : Models xs as) : Models (x::xs) (a::as)

def collect (pre : List V) : List (Arg S) → Arg S
  | [] => .done (.normal pre)
  | x::xs => x.bind fun
    | .normal items => collect (pre ++ items) xs
    | .throwValue error => .done (.throwValue error)
    | .typeError => .done .typeError

variable {xs ys : List (Arg S)}

theorem collect_eq (ok : Models xs args) (pre s) :
    effect (collect pre xs) s = Objects.CallSequence.collect s pre args := by
  induction ok generalizing pre s with
  | nil => rfl
  | @cons arg a _ _ one _ ih =>
    rw [collect,sequence,one,Objects.CallSequence.collect,Objects.Compound.chain]
    cases a s with
    | none => rfl
    | some pair =>
      obtain ⟨answer,h⟩ := pair
      cases answer with
      | normal items => exact ih (pre ++ items) h
      | typeError | throwValue => rfl

theorem collect_iff (ok : Models xs args) : Trace (collect pre xs) s out t ↔
    Objects.CallSequence.Collected s pre args (out,t) := by
  rw [Trace,trace_iff,collect_eq ok,Objects.CallSequence.collect_iff]

theorem Models.append (one : Models xs args) (two : Models ys tail) :
    Models (xs ++ ys) (args ++ tail) := by
  induction one with
  | nil => exact two
  | cons hit _ ih => exact .cons hit ih

def resumeArgs : Objects.Completion (List V) → List (Arg S) → Arg S
  | .normal items,ys => collect items ys
  | .throwValue x,_ => .done (.throwValue x)
  | .typeError,_ => .done .typeError

theorem append_eq (xs ys : List (Arg S)) (pre s) :
    effect (collect pre (xs ++ ys)) s =
      effect ((collect pre xs).bind fun r => resumeArgs r ys) s := by
  induction xs generalizing pre s with
  | nil => rw [List.nil_append,collect,sequence];rfl
  | cons a xs ih =>
    rw [List.cons_append,collect,collect,sequence,sequence,sequence]
    cases effect a s with
    | none => rfl
    | some pair =>
      obtain ⟨r,h⟩ := pair
      cases r with
      | normal items =>
        have mid := ih (pre ++ items) h
        rw [sequence] at mid
        exact mid
      | typeError | throwValue => rfl

theorem append : Trace (collect pre (xs ++ ys)) s out t ↔
    ∃ r m, Trace (collect pre xs) s r m ∧ Trace (resumeArgs r ys) m out t := by
  rw [Trace,trace_iff,append_eq,← trace_iff,← Trace,bind_iff]

theorem bypass {e} (first : Trace (collect pre xs) s (.throwValue e) t) (ys) :
    Trace (collect pre (xs ++ ys)) s (.throwValue e) t :=
  append.mpr ⟨_,_,first,done_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.EvalArgumentsComposition

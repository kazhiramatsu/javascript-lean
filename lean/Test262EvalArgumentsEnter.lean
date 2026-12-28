import Test262EvalArgumentsSpread

/-!
Direct calls after a lexical reference named eval has resolved to the current realm's intrinsic. ArgumentListEvaluation is completed before testing for an empty list. No PerformEval or host compilation gate is invoked on that branch. All abrupt argument completions are preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalArguments
open Values (Text Datum Number)
open Objects (ObjectId Heap)
open Objects.CallSequence (Argument Action single collect Collected)
open GeneratorMeta (V unpack repack ascii num)
open EvalResult (Engine Completion Site perform Performs perform_iff)

inductive Answer where
  | evaluated (c : EvalResult.Completion)
  | typeError

variable {P S : Type}

def beginEval (e : Engine P (Heap S)) (strings strict : Bool)
    (h : Heap S) (args : List (Argument S)) : Option (Answer × Heap S) := do
  let (values,t) ← collect h [] args
  match values with
  | .typeError => pure (.typeError,t)
  | .throwValue error => pure (.evaluated (.thrown error),t)
  | .normal [] => pure (.evaluated (.normal .undef),t)
  | .normal (x::_) =>
    let (c,u) ← perform e strings ⟨strict,true⟩ x t
    pure (.evaluated c,u)

inductive Entered (e : Engine P (Heap S)) (strings strict : Bool) (h : Heap S)
    (args : List (Argument S)) : Answer → Heap S → Prop where
  | failed : Collected h [] args (.typeError,t) → Entered e strings strict h args .typeError t
  | raised : Collected h [] args (.throwValue x,t) →
      Entered e strings strict h args (.evaluated (.thrown x)) t
  | empty : Collected h [] args (.normal [],t) →
      Entered e strings strict h args (.evaluated (.normal .undef)) t
  | first : Collected h [] args (.normal (x::xs),t) →
      Performs e strings ⟨strict,true⟩ x t c u → Entered e strings strict h args (.evaluated c) u

variable {e : Engine P (Heap S)} {strings strict : Bool} {h t u : Heap S}
  {args : List (Argument S)} {result : Answer}

theorem beginEval_iff : beginEval e strings strict h args = some (result,u) ↔
    Entered e strings strict h args result u := by
  constructor
  · intro ok
    obtain ⟨⟨values,t⟩,got,ok⟩ := unpack ok
    have steps := Objects.CallSequence.collect_iff.mp got
    cases values with
    | typeError => cases ok; exact .failed steps
    | throwValue x => cases ok; exact .raised steps
    | normal vs =>
      cases vs with
      | nil => cases ok; exact .empty steps
      | cons x xs =>
        obtain ⟨⟨c,last⟩,done,ok⟩ := unpack ok
        cases ok
        exact .first steps (perform_iff.mp done)
  · intro r
    cases r with
    | failed got | raised got | empty got =>
      exact repack (Objects.CallSequence.collect_iff.mpr got) rfl
    | first got ok =>
      exact repack (Objects.CallSequence.collect_iff.mpr got) (repack (perform_iff.mpr ok) rfl)

theorem argumentsThrow {error} (bad : Collected h [] args (.throwValue error,t))
    (e : Engine P (Heap S)) (strings strict : Bool) (suffix : List (Argument S)) :
    beginEval e strings strict h (args ++ suffix) = some (.evaluated (.thrown error),t) :=
  beginEval_iff.mpr (.raised (Objects.CallSequence.thrown_skips bad suffix))

theorem firstOnly {x xs c} (all : Collected h [] args (.normal (x::xs),t))
    (done : Performs e strings ⟨strict,true⟩ x t c u) :
    beginEval e strings strict h args = some (.evaluated c,u) :=
  beginEval_iff.mpr (.first all done)

theorem noValues (got : Collected h [] args (.normal [],t))
    (e : Engine P (Heap S)) (strings strict : Bool) :
    beginEval e strings strict h args = some (.evaluated (.normal .undef),t) :=
  beginEval_iff.mpr (.empty got)

end JsProof.Test262.EvalArguments

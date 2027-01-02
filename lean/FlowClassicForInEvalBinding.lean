import FlowClassicForInEvalMembership

/-!
Evaluate a declaration against the existing global cell or a private
strict binding. Its empty completion becomes undefined while its
caller value is recovered from the post-write store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForInEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ClassicForInEval (Query Outcome entries contains number index)
open ForOf (Exit Scalar Fault)
open Objects.Assign (indexKey)
variable {h : Objects.Heap Unit} {v u : Scalar} {strict : Bool} {q : Query}
  {r : ClassicForInEval.Outcome} {qs : List Query}


def bindResult (strict : Bool) : Query → Code Scalar ClassicForInEval.Outcome
  | .declare _ => .read fun v =>
    let site := ClassicForEmpty.evalVar strict (.own false v)
    (isolate (site.holding v) (ClassicForEmptyComposition.put strict (.bool true))).bind fun result =>
      match result.2.global with
      | .own _ caller => .done ⟨.undef,caller⟩
      | .missing => .blocked "missing caller"
  | _ => .read fun v => .done ⟨.bool true,v⟩

theorem bind_eq (strict q v) :
    effect (bindResult strict q) v = some (ClassicForInEval.after strict v q,v) := by
  cases q <;> cases strict <;> rfl

def evaluate (h : Objects.Heap Unit) (strict : Bool) (q : Query) : Code Scalar ClassicForInEval.Outcome :=
  .read fun v => fetch (ClassicForInEval.index v q) fun n =>
    (member h n).bind fun _ => bindResult strict q

theorem eval_eq (h strict q v) :
    effect (evaluate h strict q) v = (ClassicForInEval.eval h strict v q).map fun r => (r,v) := by
  rw [evaluate,effect,Flow.Linear.lookup,ClassicForInEval.eval]
  cases ClassicForInEval.index v q with
  | none => rfl
  | some n =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,member_eq]
    cases ClassicForInEval.contains h n with
    | false => rfl
    | true => exact bind_eq strict q v

theorem eval_iff :
    Trace (evaluate h strict q) v r u ↔ ClassicForInEval.Evaluation h strict v q r ∧ v = u := by
  rw [Trace,trace_iff,eval_eq,← ClassicForInEval.eval_iff]
  cases ClassicForInEval.eval h strict v q with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some =>
    dsimp only [Option.map]
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

end JsProof.Test262.ClassicForInEvalComposition

import FlowClassicForLetHead
import FlowSeries

/-!
Each block first resets the mutable variable, then compares the value
after leaving the loop. Blocks compose with the real intermediate store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Answer globals)
open ClassicForLet (Head Block next endOf)
open ClassicForDeep (Cell)
open ClassicForDeepComposition (put put_iff)
variable {s t : Scalar} {e : Head} {b : Block} {bs cs : List Block}


def block (b : Block) : Code Scalar Unit :=
  (assign b.initial).bind fun _ =>
    (finishAt (machine b.head) [] 1).bind fun _ => .read fun value =>
      if Answer.normal (.primitive value.datum) = b.expected then .done ()
      else .blocked "unexpected let value"

theorem block_iff : Trace (block b) s () t ↔
    ClassicForLet.Block.Success s b ∧ ClassicForLet.next b.initial b.head = t := by
  rw [Trace,trace_iff,block,sequence,assign_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,trace_iff.mp (finish_iff.mpr (breaks b.head b.initial))]
  dsimp only [Bind.bind,Option.bind,effect,endOf]
  by_cases hit : Answer.normal (.primitive (ClassicForLet.next b.initial b.head).datum) = b.expected
  · rw [ite_eq_left hit]
    constructor
    · intro done; cases done
      exact ⟨⟨put_iff.mp (trace_iff.mpr rfl),head_iff.mp (trace_iff.mpr (head_eq ..)),
        (execution_iff (model _)).mp (breaks ..),hit⟩,rfl⟩
    · rintro ⟨_,rfl⟩;rfl
  · rw [ite_eq_right hit]
    exact ⟨(fun h => nomatch h),fun h => absurd h.1.post hit⟩

abbrev run := Flow.Series.compile block

theorem run_iff : Trace (run bs) s () t ↔ ClassicForLet.Runs s bs t := by
  induction bs generalizing s with
  | nil =>
    rw [run,Flow.Series.compile,done_iff,and_iff_right rfl]
    constructor
    · rintro rfl;exact .nil
    · intro h;cases h;rfl
  | cons b bs ih =>
    rw [run,Flow.Series.compile,AnnexEvalComposition.then_iff]
    constructor
    · rintro ⟨_,tr,rest⟩
      obtain ⟨first,rfl⟩ := block_iff.mp tr
      exact .cons first (ih.mp rest)
    · intro h
      cases h with
      | cons first more => exact ⟨_,block_iff.mpr ⟨first,rfl⟩,ih.mpr more⟩

theorem append : Trace (run (bs ++ cs)) s () t ↔
    ∃ u, Trace (run bs) s () u ∧ Trace (run cs) u () t :=
  Flow.Series.trace_append

end JsProof.Test262.ClassicForLetComposition

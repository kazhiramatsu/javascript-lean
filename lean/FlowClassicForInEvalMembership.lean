import FlowSparseArrayLiteral
import FlowClassicForEmptyCell
import FlowClassOrdinaryLookup
import FlowLinearSnapshot
import Test262ClassicForInEvalSequence

/-!
Resolve an in expression as a one-object descriptor lookup. A present
descriptor suffices without invoking its getter. A missing descriptor
cannot certify this positive fragment, even with a longer prototype path.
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


def allocate (xs : List Nat) : Code Scalar (Objects.Heap Unit) :=
  (SparseArray.literal (some 1) (entries xs)).bind fun o =>
    .done ⟨[o,Objects.Arrays.build (some 2) 0 [],{}],()⟩

theorem allocate_eq (xs : List Nat) (v : Scalar) :
    effect (allocate xs) v = (ClassicForInEval.create xs).map fun heap => (heap,v) := by
  rw [allocate,sequence,SparseArray.literal_eq,ClassicForInEval.create]
  cases Objects.Arrays.literal (some 1) (entries xs) <;> rfl

def member (h : Objects.Heap Unit) (n : Nat) : Code Scalar Unit :=
  require (n ≤ 1000) ((isolate h (Flow.OrdinaryAccess.lookup 0 (indexKey n) 1)).bind
    fun hit => insist hit.1.isSome (.done ()))

theorem member_eq (h : Objects.Heap Unit) (n : Nat) (v : Scalar) :
    effect (member h n) v = if ClassicForInEval.contains h n then some ((),v) else none := by
  rw [member,require,ClassicForInEval.contains]
  by_cases ok : n ≤ 1000
  · rw [ite_eq_left ok,decide_eq_true ok,Bool.true_and,sequence,isolate_eq,
      implementation_eq (Flow.OrdinaryAccess.lookup_iff ..)]
    cases Objects.search h 0 (indexKey n) 1 with
    | none => rfl
    | some x => cases x <;> rfl
  · rw [ite_eq_right ok,decide_eq_false ok,Bool.false_and];rfl

theorem member_iff {n : Nat} : Trace (member h n) v () v ↔ ClassicForInEval.Present h n := by
  rw [Trace,trace_iff,member_eq,← ClassicForInEval.contains_iff]
  cases ClassicForInEval.contains h n
  · exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

end JsProof.Test262.ClassicForInEvalComposition

import FlowForOfValuesProducer
import Test262ForOfValuesRead

/-!
Compare each observation in order, require both streams to end together
and then verify the explicit count. A grid has separate checks for the
first element, the remaining elements and each restarted inner loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfValuesComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final Cursor Client Text)
open ForOf.Sequence (Log incremented finish ready Row afterInner reset)
open ForOfComposition (Actions Models generator generator_model Acts BodyCode Execution)
variable {A : Type} {xs ys : List Scalar}
open ForOf.Sequence (Producer Report Counter Pattern Segments pieces)
open Values.Text (SurrogatePair)
variable {p : Program} {r : Report}

def equal : List Scalar → List Scalar → Query.Op Unit
  | [],[] => .done ()
  | x::more,y::rest => insist (decide (x = y)) (equal more rest)
  | _,_ => .blocked "stream lengths differ"

theorem equal_iff :
    Query.eval (equal xs ys) = some () ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
    | cons y ys => rw [equal,Query.require_iff,decide_eq_true_eq,ih,List.cons.injEq]

def same (a b : Scalar) : Query.Op Unit := insist (decide (b = a)) (.done ())

theorem same_iff (a b : Scalar) :
    Query.eval (same a b) = some () ↔ decide (b = a) = true := by
  rw [same,Query.require_iff]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

def pattern (p : Pattern) : List Scalar → Query.Op Unit
  | [] => .blocked "missing first observation"
  | x::tail => insist (decide (p.count = tail.length + 1)) <|
      insist (decide (p.first = x)) (Flow.Series.compile (same p.later) tail)

theorem pattern_iff (p : Pattern) (xs : List Scalar) :
    Query.eval (pattern p xs) = some () ↔ p.accept xs = true := by
  cases xs with
  | nil => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | cons x tail =>
    rw [pattern,Query.require_iff,Query.require_iff,Query.every (same_iff _),
      Pattern.accept,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
      decide_eq_true_eq,and_assoc]

def checkRow (p : Pattern) (r : Row) : Query.Op Unit := fetch r.inner (pattern p)

theorem row_iff (p : Pattern) (r : Row) :
    Query.eval (checkRow p r) = some () ↔ ForOf.Sequence.innerOK p r = true := by
  rw [checkRow,ForOf.Sequence.innerOK]
  cases r.inner with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some ys => exact pattern_iff p ys

def observe : Program → Report → Query.Op Unit
  | .flat _ expected n,.flat xs => (equal xs expected).bind fun _ =>
      insist (decide (xs.length = n)) (.done ())
  | .nested _ outer inner,.nested rows =>
      (pattern outer (rows.map Row.outer)).bind fun _ =>
        Flow.Series.compile (checkRow inner) rows
  | _,_ => .blocked "report type"

theorem observed (p : Program) (r : Report) :
    Trace (observe p r) () () () ↔ ForOf.Sequence.accept p r = true := by
  rw [Trace,Query.trace]
  cases p <;> cases r
  · rw [observe,Query.then_iff,equal_iff,Query.require_iff,decide_eq_true_eq,
      ForOf.Sequence.accept,decide_eq_true_eq]
    exact and_congr Iff.rfl ⟨And.left,fun h => ⟨h,rfl⟩⟩
  · exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  · exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  · rw [observe,Query.then_iff,pattern_iff,Query.every (row_iff _),
      ForOf.Sequence.accept,ForOf.Sequence.checkGrid,Bool.and_eq_true]

def profile : ForOfComposition.Profile Program Report :=
  ⟨ForOf.Sequence.profile,evaluate,observe,evaluated,observed⟩

end JsProof.Test262.ForOfValuesComposition

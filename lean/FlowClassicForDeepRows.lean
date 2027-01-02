import FlowClassicForDeepLevel

/-!
Compile each level recursively from the source bounds. A child is
called with the actual prefix and previous output. The traversal is
proved equal to the independent row table for arbitrary depth.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForDeepComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff within within_iff)
open ClassicForDeep (Child Bound Row width rows appended line text finished)
open ForOf (Exit Scalar)
open Values (Text)


def digits : Row → Code Text Text
  | [] => .done [10]
  | x::xs => (digits xs).bind fun tail => .done ((48+x)::tail)

theorem digits_eq (path : Row) (s : Text) :
    effect (digits path) s = some (line path,s) := by
  induction path with
  | nil => rfl
  | cons _ _ ih => rw [digits,sequence,ih];rfl

def evaluate : List Bound → Body
  | [] => fun path => (digits path).bind fun row =>
      .read fun t => .write (t ++ row) (.done (.normal (some (.text (t ++ row)))))
  | b::bs => fun path => level (evaluate bs) path (width b path)

theorem evaluation (bs : List Bound) : Implements (evaluate bs) (ClassicForDeep.evaluate bs) := by
  induction bs with
  | nil => intro path s; rw [evaluate,sequence,digits_eq];rfl
  | cons b bs ih => intro path s; exact level_eq ih path (width b path) s

theorem flattened (bs path s) :
    Trace (evaluate bs path) s (.normal (some (.text (s ++ text (rows bs path)))))
      (s ++ text (rows bs path)) := by
  rw [Trace,trace_iff,evaluation bs,ClassicForDeep.flatten];rfl

def Nested : List Bound → Row → Prop
  | [],path => ∀ t, Trace (evaluate [] path) t (.normal (some (.text (t ++ line path)))) (t ++ line path)
  | b::bs,path =>
    ∃ limit, b.read path = some limit ∧ limit ≤ 1 ∧
      (∀ t, Execution (counter (evaluate bs) path (limit+1)) [] (limit+2) ⟨0,t⟩
        (finished (limit+1) (t ++ text (rows (b::bs) path)))) ∧
      ∀ i, i ≤ limit → Nested bs (path ++ [i])

theorem nested_iff {bs path} : Nested bs path ↔ ClassicForDeep.Nested bs path := by
  induction bs generalizing path with
  | nil =>
    rw [Nested,ClassicForDeep.Nested]
    apply forall_congr'
    intro t
    rw [Trace,trace_iff,evaluation [],Option.some.injEq]
    exact Iff.rfl
  | cons b bs ih =>
    rw [Nested,ClassicForDeep.Nested]
    exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (forall_congr' fun _ => execution_iff (counter_models (evaluation bs) ..))
        (forall_congr' fun _ => imp_congr Iff.rfl ih)))

end JsProof.Test262.ClassicForDeepComposition

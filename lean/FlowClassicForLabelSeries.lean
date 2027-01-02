import FlowClassicForLabelOuter
import FlowSeries
import Test262ClassicForLabel

/-!
Every job starts on the state left by its predecessor. For each
nested layout the inner execution and the equivalence of local
targets hold for every incoming state, including prior writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLabelComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models within within_iff execution_iff Execution)
open ClassicForLabel (Counter Transfer Target State jump discharge takeSingle takePair digit inner)
open ForOf (Exit)
variable {S : Type} {how : Transfer} {target : Target} {cut limit : Nat}
  {s t : ClassicForLabel.State}
open ClassicForLabel (Layout outer Job)
variable {j : Job} {layout : Layout} {jobs : List Job} {p : ClassicForLabel.Program}


def statements (jobs : List Job) := Flow.Series.compile command jobs

theorem series_iff : Trace (statements jobs) s () t ↔ ClassicForLabel.Series jobs s t := by
  induction jobs generalizing s with
  | nil =>
    rw [statements,Flow.Series.compile,done_iff,and_iff_right rfl]
    exact ⟨fun eq => by cases eq;exact .nil,fun tr => by cases tr;rfl⟩
  | cons j jobs ih =>
    change Trace ((command j).bind fun _ => statements jobs) s () t ↔ _
    rw [AnnexEvalComposition.then_iff]
    constructor
    · rintro ⟨u,first,rest⟩
      exact .cons (complete_iff.mp first) (ih.mp rest)
    · intro tr
      cases tr with
      | cons first rest => exact ⟨_,complete_iff.mpr first,ih.mpr rest⟩

theorem cut_jobs {xs ys : List Job} :
    Trace (statements (xs ++ ys)) s () t ↔
      ∃ u, Trace (statements xs) s () u ∧ Trace (statements ys) u () t :=
  Flow.Series.trace_append

def NestedSound (j : Job) : Prop :=
  match j.layout with
  | .single => True
  | .pairs target =>
    (∀ s : ClassicForLabel.State, ∃ n r, n ≤ s.i+2 ∧
      Execution (nested j.how j.cut target) ["nested"] n s r ∧
      Trace (row j.how j.cut target) s (discharge (some "nested") r.exit) r.state ∧
      r.state.i = s.i) ∧
    ∀ s, effect (perform j.how j.cut j.limit (.pairs .nearest)) s =
      effect (perform j.how j.cut j.limit (.pairs .nested)) s

theorem nested_iff : NestedSound j ↔ ClassicForLabel.NestedSound j := by
  unfold NestedSound ClassicForLabel.NestedSound
  cases j.layout with
  | single => exact Iff.rfl
  | pairs target =>
    apply and_congr
    · apply forall_congr'; intro s
      apply exists_congr; intro n
      apply exists_congr; intro r
      exact and_congr Iff.rfl (and_congr (execution_iff (nested_models ..))
        (and_congr (by rw [Trace,trace_iff,row_eq,Option.some.injEq]) Iff.rfl))
    · apply forall_congr'; intro s
      rw [perform_eq,perform_eq,Option.some.injEq]

def Observed (p : ClassicForLabel.Program) := ∃ t, Trace (statements (p.first::p.rest)) {} () t

theorem observed_iff : Observed p ↔ ClassicForLabel.Observed p := exists_congr fun _ => series_iff

end JsProof.Test262.ClassicForLabelComposition

import ObjectIntlLunarFieldsQueries

/-!
Assume the formatter's calendar conversion and pattern data agree
with the shared provider on queried instants. The Korean single-date
helper reads a Temporal year once. Its unused value is abstract and
does not influence the assertion schedule. Require that extra access
to complete in the Temporal lane only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
structure Program where
  calendar : Calendar
  range : Bool
  queries : List Query
  deriving Repr, Lean.ToExpr

def Program.temporal (p : Program) := decide (p.calendar = .dangi) && !p.range

def Program.validate (p : Program) :=
  decide (p.queries.length = if p.range then 2 else 3) &&
  p.queries.all fun q => decide (q.isRange = p.range) && requests p.calendar q

def verify (extra : Bool) (p : Program) :=
  decide (p.temporal = extra) && p.validate

inductive Start : Bool → Option Int → Prop
  | main : Start false none
  | dangi (year : Int) : Start true (some year)

def Agrees (data : Host) (p : Program) :=
  ∀ q ∈ p.queries, q.render p.calendar data = q.render p.calendar model

structure Passed (extra : Bool) (p : Program) : Prop where
  needs : p.temporal = extra
  count : p.queries.length = if p.range then 2 else 3
  execute : ∀ data, Agrees data p → ∀ offset, Start extra offset →
    ∀ q ∈ p.queries, q.isRange = p.range ∧ Interpreted p.calendar q ∧
      ∃ xs, q.render p.calendar data = some xs ∧ Compared xs q

theorem verified {extra p} (ok : verify extra p = true) : Passed extra p := by
  rw [verify,Program.validate,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,Values.checked_all] at ok
  refine ⟨ok.1,ok.2.1,?_⟩
  intro data agrees off startup query hit
  have call := ok.2.2 query hit
  rw [Bool.and_eq_true,decide_eq_true_eq] at call
  have ready := interpreted call.2
  rw [agrees query hit]
  exact ⟨call.1,ready,ready.selected⟩

theorem examplesRun {extra p} (ok : verify extra p = true) (q : Query) (hit : q ∈ p.queries) :
    Interpreted p.calendar q := by
  have check := (verified ok).execute model (fun _ _ => rfl)
  cases extra
  · exact (check _ .main q hit).2.1
  · exact (check _ (.dangi 0) q hit).2.1

end JsProof.Objects.Intl.LunarFields

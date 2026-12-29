import Test262TemporalTableRun
import Test262TemporalMonth

/-!
The inner month loop is shared with the two-row case. Array identities
and year strings are supplied by the outer enumeration. All rows have
the same getter but each row has its own exclusive upper bound.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace JsProof.Test262.TemporalTable
open Objects Objects.Temporal
open TemporalMonth (Row Realm Live All Bounds Active Inner Vars Bound Global
  month year days leave head inner)
open TopLevel (Env)
open ArrayCallback (indexValue)

structure Months where
  program : TemporalMonth.Program
  more : List Row
  deriving Lean.ToExpr

def Months.rows (x : Months) := x.program.a :: x.program.b :: x.more

def entriesOnly (p : TemporalMonth.Program) :=
  match p.source with
  | .entries => true
  | _ => false

def qualified (p : TemporalMonth.Program) (row : Row) :=
  p.range row ∧ All p row

def acceptable (p : TemporalMonth.Program) (row : Row) :=
  decide (p.range row) && p.rowOK row

def Months.check (x : Months) :=
  let p := x.program
  entriesOnly p && (p.known && (decide (Bounds p) &&
    (decide (x.rows.length ≤ Arrays.maxLength) &&
    (Enumerate.Indexed.increasing Row.year 0 x.rows && x.rows.all (acceptable p)))))

structure ValidMonths (x : Months) : Prop where
  source : x.program.source = .entries
  known : x.program.known = true
  bounds : Bounds x.program
  length : x.rows.length ≤ Arrays.maxLength
  indices : Enumerate.Indexed.increasing Row.year 0 x.rows = true
  rows : ∀ row ∈ x.rows, qualified x.program row

theorem eachOfAll {xs : List α} {f : α → Bool} (h : xs.all f = true) :
    ∀ a ∈ xs, f a = true := by
  induction xs with
  | nil => intro a bad; contradiction
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    intro b mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact h.1
    exact ih h.2 _ later

theorem months {x : Months} (ok : x.check = true) : ValidMonths x := by
  simp only [Months.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨source,known,bounds,length,order,each⟩ := ok
  refine ⟨?_,known,bounds,length,order,?_⟩
  · unfold entriesOnly at source
    split at source <;> first | contradiction | assumption
  intro row mem
  have h := eachOfAll each row mem
  rw [acceptable,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,(TemporalMonth.row_iff h.1).mp h.2⟩

namespace Months

variable {S : Type} {x : Months} {r : Realm} {w t : World S}

def Ready (r : Realm) (x : Months) (w : World S) (cell : Values.Text × Objects.Value) :=
  ∃ row ∈ x.rows, ∃ i : ObjectId, cell = (TemporalMonth.decimal row.year,.object i) ∧
    TemporalYear.Table w r.arrayProto i row.cells

def Observe (strict : Bool) (r : Realm) (x : Months) : Body S :=
  fun name val env w out t =>
    ∃ row ∈ x.rows, ∃ i active after, name = TemporalMonth.decimal row.year ∧
      val = .object i ∧ Active strict x.program row (some i) env active ∧
      Inner strict r x.program row (some i) active w after t ∧ out = leave env after ∧
      out.read (.script strict) month = some (indexValue (x.program.stop row)) ∧
      out.read (.script strict) year = some (TemporalMonth.yearText row.year) ∧
      out.read (.script strict) days = some (.object i)

def rule (strict : Bool) (r : Realm) (ok : ValidMonths x) :
    Rule r (Observe (S:=S) strict r x) where
  ready := Ready r x
  inv := fun env w => Live r x.program w ∧ Vars x.program env
  keep := by
    rintro w t z ⟨row,mem,i,eq,table⟩ e
    exact ⟨row,mem,i,eq,(e.2 _ _ table).1⟩
  extend := fun h e => ⟨h.1.keep e,h.2⟩
  advance := by
    rintro env w name val _ ⟨live,vars⟩ ⟨row,mem,i,eq,table⟩
    obtain ⟨range,every⟩ := ok.rows row mem
    have bound : Bound r x.program row w (some i) := .entry ok.source table
    obtain ⟨active,entered⟩ := head strict vars bound
    obtain ⟨_,old,initialized⟩ := entered.2.2.1
    obtain ⟨after,t,loop⟩ := inner strict live ok.bounds range every bound
      (env:=active) entered.2.2.1.1 initialized
    obtain ⟨post,counter,_,written,cells⟩ := entered.2.2.2 after loop.2.2.1
    have field := written (by rw [ok.source];intro;contradiction)
    rw [TemporalMonth.yearAtom,ok.source] at field
    cases eq
    exact ⟨_,t,⟨row,mem,i,active,after,rfl,rfl,entered,loop,rfl,
      counter,field,cells ok.source _ rfl⟩,loop.2.2.2.2,live.keep loop.2.2.2.2,post⟩

end Months
end JsProof.Test262.TemporalTable

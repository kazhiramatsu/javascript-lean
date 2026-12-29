import ObjectTemporalCivilEra

/-!
CalendarMergeFields for positive integer month and day properties and
signed years. Each property is either present with a primitive value
or absent. Unsupported properties of partial date bags are filtered
before checking whether any field was supplied. Clock fields are fixed
by the client grammar and cannot be changed by a partial date bag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.Civil

structure Fields where
  year : Option Int := none
  month : Option Nat := none
  monthCode : Option Code := none
  day : Option Nat := none
  era : Option String := none
  eraYear : Option Int := none
  deriving Repr, DecidableEq, Lean.ToExpr

def Eras.supported (e : Eras) := decide (e ≠ .absent)

def Fields.prepare (f : Fields) (e : Eras) (k : CalendarYear.Kind) : Fields :=
  { f with day := if k = .yearMonth then none else f.day
           era := if e.supported then f.era else none
           eraYear := if e.supported then f.eraYear else none }

def Fields.anyMonth (f : Fields) := f.month.isSome || f.monthCode.isSome
def Fields.anyEra (f : Fields) := f.era.isSome || f.eraYear.isSome
def Fields.anyDate (f : Fields) := f.day.isSome || f.anyMonth
def Fields.supplied (f : Fields) := f.year.isSome || f.anyEra || f.anyDate

def overlay (fresh old : Option α) (ignore : Bool) :=
  match fresh with
  | some x => some x
  | none => if ignore then none else old

/-- Apply the extra exclusions in NonISOFieldKeysToIgnore. Only inherited
values are dropped. A fresh pair (month, monthCode) remains subject to
consistency checking even when both keys are in the ignore list. -/
def Fields.merge (base : Fields) (e : Eras) (extra : Fields) : Fields :=
  let replaceYear := e.supported && (extra.year.isSome || extra.anyEra)
  let replaceEra := replaceYear || (decide (e = .japanese) && extra.anyDate)
  { year := overlay extra.year base.year replaceYear
    month := overlay extra.month base.month extra.anyMonth
    monthCode := overlay extra.monthCode base.monthCode extra.anyMonth
    day := overlay extra.day base.day false
    era := overlay extra.era base.era replaceEra
    eraYear := overlay extra.eraYear base.eraYear replaceEra }

def Place.fields (p : Place) (k : CalendarYear.Kind) (z : Year) : Fields :=
  { year := some p.year, monthCode := some (z.code p.month)
    day := if k = .yearMonth then none else some p.day }

def Fields.incomplete (f : Fields) (e : Eras) (k : CalendarYear.Kind) : Bool :=
  (f.year.isNone && !(e.supported && f.era.isSome && f.eraYear.isSome)) ||
  (e.supported && (f.era.isSome != f.eraYear.isSome)) ||
  (decide (k ≠ .yearMonth) && f.day.isNone) || !f.anyMonth

theorem replace_month (b : Fields) (e : Eras) (m : Nat) :
    (b.merge e {month := some m}).monthCode = none ∧
    (b.merge e {month := some m}).month = some m := ⟨rfl,rfl⟩

theorem replace_code (b : Fields) (e : Eras) (c : Code) :
    (b.merge e {monthCode := some c}).month = none ∧
    (b.merge e {monthCode := some c}).monthCode = some c := ⟨rfl,rfl⟩

theorem keep_both (b : Fields) (e : Eras) (m : Nat) (c : Code) :
    (b.merge e {month := some m,monthCode := some c}).month = some m ∧
    (b.merge e {month := some m,monthCode := some c}).monthCode = some c := ⟨rfl,rfl⟩

theorem replace_era (b : Fields) (e : Eras) (h : e.supported) (a : String) (n : Int) :
    (b.merge e {era := some a,eraYear := some n}).year = none := by
  unfold Fields.merge
  rw [h]
  rfl

theorem replace_year (b : Fields) (e : Eras) (h : e.supported) (y : Int) :
    (b.merge e {year := some y}).era = none ∧
    (b.merge e {year := some y}).eraYear = none := by
  unfold Fields.merge
  rw [h]
  exact ⟨rfl,rfl⟩

theorem mid_year (b f : Fields) (day : f.anyDate) (era : f.era = none) (n : f.eraYear = none) :
    (b.merge .japanese f).era = none ∧ (b.merge .japanese f).eraYear = none := by
  unfold Fields.merge
  have erase : (decide (Eras.japanese = .japanese) && f.anyDate) = true := by
    rw [day]
    rfl
  dsimp only
  rw [erase,Bool.or_true,era,n]
  exact ⟨rfl,rfl⟩

theorem needs_era (b : Fields) (e : Eras) (k : CalendarYear.Kind) (h : e.supported) (n : Int) :
    (b.merge e {eraYear := some n}).incomplete e k = true := by
  unfold Fields.incomplete Fields.merge
  rw [h]
  rfl

theorem needs_eraYear (b : Fields) (e : Eras) (k : CalendarYear.Kind) (h : e.supported) (a : String) :
    (b.merge e {era := some a}).incomplete e k = true := by
  unfold Fields.incomplete Fields.merge
  rw [h]
  rfl

theorem absent_era (k : CalendarYear.Kind) (a : String) (n : Int) :
    (Fields.prepare {era := some a,eraYear := some n} .absent k).supplied = false := by
  cases k <;> rfl

end JsProof.Objects.Temporal.Civil

import ObjectIntlLunarCompareFormat

/-!
Scope of the two source loops. A provider supplies actual seed years,
calendar tables, successful date construction, and English labels. It does
not supply the result of the consumer, a comparison, or an assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCompare
open Temporal.Civil
open Values (Text Number)
open Options (ascii)
open NumberSpan (Item)

def roster (lunar : Bool) : List System :=
  if lunar then [.chinese,.dangi,.hebrew] else
    [.fixed .buddhist,.fixed .coptic,.fixed .ethioaa,.fixed .ethiopic,.fixed .gregory,
     .fixed .indian,.fixed .civil,.fixed .tbla,.umalqura,.fixed .japanese,.fixed .persian,.fixed .roc]

def maximum (l : Bool) := if l then 30 else 31
def limit (l : Bool) (z : Year) := if l then z.widths.length else 12
def seed (i : Nat) : Temporal.Date := ⟨2050 - (i : Int),1,1⟩

structure Annual (s : System) (i : Nat) (y : Int) (z : Year) : Prop where
  plan : s.plan y = some z
  start : z.start ≤ (seed i).epochDays
  finish : (seed i).epochDays < z.start + z.widths.sum

structure Run where
  year : System → Nat → Int
  plan : System → Nat → Year
  date : System → Nat → Nat → DateValue
  parts : System → Nat → Nat → List Item

abbrev RowCheck := System → Int → Nat → DateValue → List Item → Prop

def Every (l : Bool) (run : Run) (check : RowCheck) : Prop :=
  ∀ s, s ∈ roster l → ∀ i : Nat, i < 101 →
    Annual s i (run.year s i) (run.plan s i) ∧
      ∀ j : Nat, j < limit l (run.plan s i) →
        check s (run.year s i) (j+1) (run.date s i j) (run.parts s i j)

def Supplied (l : Bool) (run : Run) : Prop :=
  Every l run fun s y m v ps => construct s y m (maximum l) = some v ∧
    CalendarData l s y (utc v) ps

def Compared (l : Bool) (run : Run) : Prop :=
  Every l run fun s y m v ps => Converted s y m (maximum l) v ∧
    Observed l (hebrew s) ps (expected l (v.read s .date))

theorem allMonths (l : Bool) (run : Run) (supply : Supplied l run) : Compared l run := by
  intro s inside i year
  obtain ⟨annual,each⟩ := supply s inside i year
  refine ⟨annual,?_⟩
  intro j within
  exact agreement (each j within).1 (each j within).2

theorem ordinary : (roster false).length * 101 * limit false z * 6 = 87264 := by
  change (12:Nat)*101*12*6 = 87264
  kernel_rfl

end JsProof.Objects.Intl.LunarCompare

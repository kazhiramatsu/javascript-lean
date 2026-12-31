import ObjectTemporalCivilDate

/-!
NonISOMonthDayToISOReferenceDate uses two adjacent ISO intervals.
The initial calendar year is a hint. Acceptance requires a continuous
chain of positive-width years spanning every day of both intervals.
A missing calendar year or insufficient fuel aborts the entire search.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthReference
open Values (Number Text)
open Civil
open CalendarYear (dateAt)

def firstDay := beforeYear 1900
def pivot := beforeYear 1973
def stopDay := beforeYear 2036

def startYear : Civil.System → Int
  | .chinese | .dangi => 1899
  | .hebrew => 5660
  | .iso | .fixed .gregory | .fixed .japanese => 1900
  | .fixed .buddhist => 2443
  | .fixed .roc => -11
  | .fixed .indian => 1821
  | .fixed .coptic => 1616
  | .fixed .ethiopic => 1892
  | .fixed .ethioaa => 7392
  | .fixed .persian => 1278
  | .fixed .civil | .fixed .tbla | .umalqura => 1317

structure Period where
  year : Int
  data : Year
  deriving Repr, Lean.ToExpr, DecidableEq

def Period.bound (p : Period) := p.data.start + (p.data.widths.sum : Int)
def Period.holds (p : Period) (day : Int) := p.data.start ≤ day ∧ day < p.bound

def scan (s : Civil.System) : Nat → Int → Int → Option (List Period)
  | 0,_,_ => none
  | fuel+1,y,next =>
    if stopDay ≤ next then some [] else
    match s.plan y with
    | none => none
    | some z =>
      if z.start = next ∧ z.start < (Period.mk y z).bound then
        (scan s fuel (y+1) (Period.mk y z).bound).map (.cons ⟨y,z⟩)
      else none

def periods (s : Civil.System) : Option (List Period) := do
  let z ← s.plan (startYear s)
  guard (z.start ≤ firstDay)
  scan s 145 (startYear s) z.start

inductive Covers (s : Civil.System) : Int → Int → List Period → Prop where
  | done {y next : Int} : stopDay ≤ next → Covers s y next []
  | add {y next : Int} {z : Year} {xs : List Period} :
    s.plan y = some z → z.start = next → z.start < (Period.mk y z).bound →
    Covers s (y+1) (Period.mk y z).bound xs → Covers s y next (⟨y,z⟩::xs)

def Complete (s : Civil.System) (xs : List Period) :=
  ∃ start, start ≤ firstDay ∧ Covers s (startYear s) start xs

end JsProof.Objects.Temporal.MonthReference

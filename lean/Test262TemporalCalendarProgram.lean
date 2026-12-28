import Test262TemporalCalendarRows

/-!
The program records which syntax supplied each calendar identifier.
The same site, argument literal and expected exception are shared by
all assertions in a single loop body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

structure Fields where
  data : Bag
  trailingUTC : Bool
  deriving Lean.ToExpr

structure Program where
  site : Site
  binding : Option Fixture
  early : Bool
  pairs : Bool
  rows : List Row
  fields : Option Fields
  fault : Fault
  attempts : List Attempt
  deriving Lean.ToExpr

def Program.field (p : Program) := p.fields.isSome

def allowed (s : Site) : Bool :=
  (TemporalTypes.dates s.family || decide (s.family = .monthDay)) &&
  match s.op with
  | .compare | .fromString | .equals | .since | .until => true
  | _ => false

def legal (s : Site) (b : Option Fixture) : Attempt → Bool
  | .plainTimeBag | .offset _ => false
  | a => a.admitted s b

def layout : Option Fields → Bool
  | none => true
  | some props =>
    TemporalTypes.admissible [.year,.month,.monthCode,.day,.timeZone] props.data &&
    (!props.trailingUTC || (TemporalTypes.lookup .timeZone props.data).isNone)

def readyRow (p : Program) (row : Row) :=
  decide (p.pairs = row.label.isSome) && accepts p.field p.fault row.sample

def check (p : Program) :=
  p.site.target.admitted && allowed p.site && layout p.fields &&
    TemporalInvalid.prepared p.site p.binding &&
    decide (p.rows.length ≤ Arrays.maxLength) && !p.rows.isEmpty &&
    !p.attempts.isEmpty && p.attempts.all (legal p.site p.binding) && p.rows.all (readyRow p)

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  route : allowed p.site = true
  layout : layout p.fields = true
  setup : TemporalInvalid.prepared p.site p.binding = true
  small : p.rows.length ≤ Arrays.maxLength
  inputs : p.rows.isEmpty = false
  calls : p.attempts.isEmpty = false
  admitted : ∀ a, a ∈ p.attempts → legal p.site p.binding a = true
  shape : ∀ row, row ∈ p.rows → p.pairs = row.label.isSome
  rows : ∀ row, row ∈ p.rows → accepts p.field p.fault row.sample = true

theorem checked {p : Program} (h : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨listed,route⟩,layout⟩,setup⟩,small⟩,inputs⟩,calls⟩,admitted⟩,rows⟩ := h
  have good := (Values.checked_all _ _).mp rows
  refine ⟨TemporalBuiltin.listed listed,route,layout,setup,small,inputs,calls,
    (Values.checked_all _ _).mp admitted,?_,?_⟩
  · intro row member
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (good row member)).1
  · intro row member
    exact (Bool.and_eq_true _ _ |>.mp (good row member)).2

end JsProof.Test262.TemporalCalendar

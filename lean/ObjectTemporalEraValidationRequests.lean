import ObjectTemporalCivilRead
import ObjectTemporalMonthReferenceDate

/-!
An incomplete era pair causes a field-completeness error before
era lookup. A complete unknown era reaches that lookup and fails
there. An era-less calendar drops both fields during preparation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.EraValidation
open Values (Number Text)
open Civil MonthReference

structure Request where
  system : Civil.System
  family : Family
  input : Fields
  clock : Time

def Request.kind (q : Request) : CalendarYear.Kind :=
  if q.family = .yearMonth then .yearMonth else .date

def Request.prepared (q : Request) := q.input.prepare q.system.eras q.kind

def missing (q : Request) := q.prepared.incomplete q.system.eras q.kind

def unknown (q : Request) :=
  !missing q && match q.prepared.era,q.prepared.eraYear with
  | some name,some n => (q.system.eras.toYear name n).isNone
  | _,_ => false

def MissingPair (q : Request) :=
  q.system.eras.supported ∧ q.prepared.era.isSome ∧ q.prepared.eraYear = none ∧ missing q

def Unknown (q : Request) :=
  missing q = false ∧ ∃ name n, q.prepared.era = some name ∧ q.prepared.eraYear = some n ∧
    q.system.eras.toYear name n = none

def unpaired (q : Request) :=
  q.system.eras.supported && q.prepared.era.isSome && q.prepared.eraYear.isNone && missing q

variable {q : Request}

theorem incomplete (ok : unpaired q) : MissingPair q := by
  rw [unpaired,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,Option.isNone_iff_eq_none.mp ok.1.2,ok.2⟩

theorem unrecognized (ok : unknown q) : Unknown q := by
  rw [unknown,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,?_⟩
  have miss := ok.2
  split at miss
  · rename_i a b h k
    exact ⟨a,b,h,k,Option.isNone_iff_eq_none.mp miss⟩
  · cases miss

theorem cannot_resolve (bad : Unknown q) : q.prepared.resolveYear q.system.eras = none := by
  obtain ⟨_,a,n,name,year,invalid⟩ := bad
  rw [Fields.resolveYear,name,year]
  dsimp only
  rw [invalid]
  rfl

theorem ignored (absent : q.system.eras = .absent) :
    q.prepared.era = none ∧ q.prepared.eraYear = none ∧
    q.prepared.resolveYear q.system.eras = q.input.year := by
  rw [Request.prepared,absent]
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Temporal.EraValidation

import Test262IntlDurationTimeNumber
import ObjectIntlResultEntries

/-!
The row and column arrays have different identities. Resolve names to
their corresponding rows through ordinary enumerable data properties.
No callback or user-visible alias can inspect a partially built literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


open Intl.Duration (Store)
open Intl.ResultTable (Readable result fields Good)
open GeneratorMeta (ascii)
open IntlDurationPower (service Case)
open IntlDurationReject (Stable stable)
open ArrayJoin.Dense (array)

def keys := periods.map (fun k => ascii k.axis.name)
def address (g : Bool) : Nat := if g then 20 else 12

def Period.slot (g : Bool) : Period → Nat
  | .days => address g + 1
  | .hours => address g + 2
  | .minutes => address g + 3
  | .seconds => address g + 4
  | .milliseconds => address g + 5
  | .microseconds => address g + 6
  | .nanoseconds => address g + 7

def fill (g : Bool) (key : Text) : Objects.Value :=
  match periods.find? (fun k => decide (ascii k.axis.name = key)) with
  | some k => .object (k.slot g)
  | none => .undef

def numbersOf (g : Bool) (k : Period) : List Objects.Value :=
  (tests g k).map fun c => .primitive (.number c.value)

def column (g : Bool) (k : Period) := array id (numbersOf g k)
def dict (g : Bool) := result (fill g) keys

def build (g : Bool) (h : Store) : Store :=
  periods.foldl (fun s k => (s.allocate (column g k)).2) (h.allocate (dict g)).2
def heap := build true (build false service.created)

structure Data (g : Bool) (h : Store) : Prop where
  table : h.node (address g) = some (dict g)
  rows : ∀ k : Period, h.node (k.slot g) = some (column g k)

theorem loaded (g : Bool) : Data g heap := by
  constructor
  · cases g <;> kernel_rfl
  · intro k
    cases g <;> cases k <;> kernel_rfl

theorem stored : Stable service heap := ⟨rfl,rfl,rfl⟩

theorem Data.kept {h t : Store} {g} (data : Data g h)
    (same : ∀ {i o}, h.node i = some o → t.node i = some o) : Data g t :=
  ⟨same data.table,fun k => same (data.rows k)⟩

theorem named (g : Bool) (k : Period) :
    fill g (ascii k.axis.name) = .object (k.slot g) := by
  cases k <;> rfl

theorem ordered : Good keys :=
  Intl.ResultTable.admitted (by kernel_rfl)

theorem Data.contents {g h} (data : Data g h) (k : Period) :
    Readable h (k.slot g) (numbersOf g k) :=
  Iteration.Indexed.Literal.dense _ (data.rows k) (by cases g <;> cases k <;> decide)

end JsProof.Test262.IntlDurationTime

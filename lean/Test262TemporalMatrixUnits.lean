import Test262TemporalMatrixLiteral

/-!
Preserve the exact numbers from the unit array. A year-month has
only two numerical bindings and supplies literal zeroes in place of
weeks and days. The expected helper arguments must match this choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalBoundary (num)

def Case.bindings (c : Context) (x : Case) : List (Key × V) :=
  let d := x.expected
  let base : List (Key × V) := [(key "largestUnit",.primitive (.text x.largest)),
    (key "years",num d.years),(key "months",num d.months)]
  if c.p.kind = .yearMonth then base else
    base ++ [(key "weeks",num d.weeks),(key "days",num d.days)]

def Case.values (c : Context) (x : Case) := (x.bindings c).map Prod.snd

def WriteCase (r : Host) (c : Context) (S : Type) : Eval Case Case S :=
  fun x w y t => y.item = x ∧ TemporalBoundary.Dense.Build r.prior w (x.values c) y.id t

structure Held (r : Host) (c : Context) (v z : DateValue) (y : Entry Case)
    (w : World S) : Prop where
  table : TemporalBoundary.Dense.Table r.prior w y.id (y.item.values c)
  good : ∃ d, TemporalDistance.evaluate c v z y.item.call = some d

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}
variable {gs : List Case}

theorem held : Stable (S := S) (Held r c v z) :=
  fun _ _ _ seen ex => ⟨seen.table.keep ex,seen.good⟩

theorem units (r : Host) (w : World S)
    (good : ∀ x ∈ gs, ∃ d, TemporalDistance.evaluate c v z x.call = some d) :
    Total (WriteCase r c S) (Held r c v z) gs w := by
  intro x mem start _
  have fits : (x.values c).length ≤ Arrays.maxLength := by
    unfold Case.values Case.bindings
    dsimp only
    split
    · change 3 ≤ _
      decide
    · change 5 ≤ _
      decide
  obtain ⟨i,t,made⟩ := TemporalBoundary.Dense.build r.prior start fits
  exact ⟨⟨x,i⟩,t,⟨rfl,made⟩,made.2.2,made.2.1,good x mem⟩

structure Slot where
  row : Row
  left : ObjectId
  right : ObjectId
  first : DateValue
  second : DateValue
  units : List (Entry Case)

def Slot.front (x : Slot) : List V :=
  [.object x.left,.object x.right,.primitive (.text x.row.description)]

def Slot.cells (x : Slot) := x.front ++ x.units.map Entry.cell

def Slot.bindings (x : Slot) (rest : ObjectId) : List (Key × V) :=
  [(key "one",.object x.left),(key "two",.object x.right),
   (key "descr",.primitive (.text x.row.description)),(key "units",.object rest)]

end JsProof.Test262.TemporalMatrix

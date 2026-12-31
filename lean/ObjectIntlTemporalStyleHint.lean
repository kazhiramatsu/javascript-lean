import ObjectIntlTemporalStylePayload
import ObjectIntlTemporalEraPrefix

/-!
Readback schema for the three date fields and six clock fields.
Numbers used as substring needles have no padding, even for zero-padded
minutes. The short two-digit year keeps its decimal suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)
open TemporalEra (decimal)
open Values (Text)

structure Hint where
  needle : Text
  present : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def dateHints (s : Shape) (d : Style) : List Hint :=
  let fields := day s
  let short := decide (d = .short)
  let y := fields.year.toNat
  [⟨decimal (if short then y%100 else y),decide (s ≠ .monthDay)⟩,
   ⟨decimal fields.month,short⟩,
   ⟨decimal fields.day,decide (s ≠ .yearMonth)⟩]

def timeNeedles (s : Shape) : List Text :=
  let t := clock s
  [decimal ((t.hour+11)%12+1),decimal t.minute,decimal t.second,
    decimal t.millisecond,decimal t.microsecond,decimal t.nanosecond]

def timeFlags (t : Style) := [true,true,decide (t ≠ .short),false,false,false]

def zipHints : List Text → List Bool → List Hint
  | x::xs,y::ys => ⟨x,y⟩::zipHints xs ys
  | _,_ => []

def timeHints (s t) := zipHints (timeNeedles s) (timeFlags t)

def hiddenDates : List Text :=
  let d := day .dateTime
  [(decimal d.year.toNat).take 1,decimal d.month,decimal d.day]

def absent (xs : List Text) := xs.map (Hint.mk · false)

def weekdayHint := Hint.mk (Options.ascii "Monday") true

def dayPredicates (s d) :=
  dateHints s d ++ if s = .dateTime ∧ d = .full then [weekdayHint] else []

def expectations (s : Shape) : Request → List Hint
  | .date d => if s = .time then [] else
      dayPredicates s d ++ if s = .dateTime then absent (timeNeedles s) else []
  | .time t => if s = .dateTime then absent hiddenDates ++ timeHints s t
      else if s = .time then timeHints s t else []
  | .both d t => if s = .dateTime then dayPredicates s d ++ timeHints s t else []

def table (s : Shape) :=
  if s = .time then [] else styles.map (dateHints s)

def flags (s : Shape) :=
  if s = .time ∨ s = .dateTime then styles.map timeFlags else []

end JsProof.Objects.Intl.TemporalStyle

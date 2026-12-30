import ObjectIntlDurationLayout

/-!
The spec side walks the internal fractional slots in table order and adds mathematical contributions before deciding which units to show. Display of both hours and seconds forces a visible middle field. Only the first numeric field may carry the sign.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Styles (Form Setting)

namespace Spec

/-- The only possible rows are milliseconds, microseconds and nanoseconds.
The first selected row contributes 1/1000 of its predecessor's value. -/
def contribution (s : Styles.Slots) (d : Record) : Nat → List Axis → Int
  | _,[] => 0
  | multiplier,k::ks =>
    if (setting s k).style = .fractional then
      amount d k * (multiplier : Int) + contribution s d (multiplier / 1000) ks
    else contribution s d multiplier ks

def fraction (s : Styles.Slots) (d : Record) :=
  contribution s d 1000000 [.milliseconds,.microseconds,.nanoseconds]

def seconds (s : Styles.Slots) (d : Record) :=
  d.seconds * billion + fraction s d

structure Visible where
  hours : Bool
  minutes : Bool
  seconds : Bool
  deriving Repr, DecidableEq

def shown (s : Styles.Slots) (d : Record) (first : Axis) : Visible :=
  let h := first == .hours && (decide (d.hours ≠ 0) || showZero s .hours)
  let v := decide (seconds s d ≠ 0) || showZero s .seconds
  let m := (first == .hours || first == .minutes) &&
    (h && v || decide (d.minutes ≠ 0) || showZero s .minutes)
  ⟨h,m,v⟩

def component (s : Styles.Slots) (d : Record) (k : Axis) (sign : Bool)
    (value : Int) (digits : Bool) : Piece :=
  .number ⟨Options.ascii (singular k),(setting s k).style,value,sign && decide (value = 0) && negative d,
    !sign,if digits then some (precision s.fraction) else none⟩

def clock (seps : Separators) (s : Styles.Slots) (d : Record) (first : Axis) (sign : Bool) : Group :=
  let v := shown s d first
  let h := if v.hours then [component s d .hours sign (d.hours * billion) false] else []
  let m := if v.minutes then
    (if v.hours then [Piece.separator seps.hours] else []) ++
      [component s d .minutes (sign && !v.hours) (d.minutes * billion) false]
    else []
  let z := if v.seconds then
    (if v.minutes then [Piece.separator seps.minutes] else []) ++
      [Piece.number ⟨Options.ascii "second",(setting s .seconds).style,seconds s d,false,
        !sign || v.hours || v.minutes,some (precision s.fraction)⟩]
    else []
  h ++ m ++ z

theorem bridge {s d} (h : (shown s d .hours).hours = true)
    (z : (shown s d .hours).seconds = true) : (shown s d .hours).minutes = true := by
  unfold shown at *
  dsimp only at *
  rw [h,z];rfl

theorem width {s : Styles.Slots} {d : Record} (off : showZero s .seconds = false) :
    (shown s d .hours).seconds = (decide (seconds s d ≠ 0)) := by
  unfold shown
  dsimp only
  rw [off,Bool.or_false]

end Spec

end JsProof.Objects.Intl.Duration.Render

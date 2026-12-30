import ObjectIntlDurationNumeric

/-!
ECMA-402 §13.5.15. Process internally resolved display rows up to the first numeric time unit or preceding fractional row. Validation of the caller's slots is supplied by the constructor proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Styles (Form Setting)
namespace Spec

def nextFraction (s : Styles.Slots) (k : Axis) : Bool :=
  match k with
  | .seconds => (setting s .milliseconds).style == .fractional
  | .milliseconds => (setting s .microseconds).style == .fractional
  | .microseconds => (setting s .nanoseconds).style == .fractional
  | _ => false

def standalone (s : Styles.Slots) (d : Record) (k : Axis) (sign : Bool) : Option Group :=
  let compound := nextFraction s k
  let v := amount d k * billion + if compound then fraction s d else 0
  if showZero s k || decide (v ≠ 0)
    then some [component s d k sign v compound]
    else none

def walk (seps : Separators) (s : Styles.Slots) (d : Record) : Bool → List Axis → List Group
  | _,[] => []
  | sign,k::ks =>
    if Styles.numeric (setting s k).style then
      let block := clock seps s d k sign
      if block.isEmpty then [] else [block]
    else
      let current := standalone s d k sign
      current.toList ++ (if nextFraction s k then [] else walk seps s d (sign && current.isNone) ks)

def build (seps : Separators) (s : Styles.Slots) (d : Record) : Plan :=
  ⟨grouping s.base,walk seps s d true Styles.ordered⟩

theorem terminate_numeric {seps : Separators} {s : Styles.Slots} {d : Record}
    {k rest sign} (active : Styles.numeric (setting s k).style = true) :
    walk seps s d sign (k::rest) =
      if (clock seps s d k sign).isEmpty then [] else [clock seps s d k sign] := by
  rw [walk,active];rfl

theorem terminal_decimal {seps : Separators} {s : Styles.Slots} {d : Record}
    {k rest sign} (stand : Styles.numeric (setting s k).style = false)
    (yes : nextFraction s k = true) :
    walk seps s d sign (k::rest) = (standalone s d k sign).toList := by
  rw [walk,stand]
  dsimp only [Bool.false_eq_true,ite_false]
  rw [yes]
  cases standalone s d k sign <;> rfl

theorem consumes {seps : Separators} {s : Styles.Slots} {d : Record}
    {k rest sign g} (stand : Styles.numeric (setting s k).style = false)
    (next : nextFraction s k = false) (hit : standalone s d k sign = some g) :
    walk seps s d sign (k::rest) = g :: walk seps s d false rest := by
  rw [walk,stand]
  dsimp only [Bool.false_eq_true,ite_false]
  rw [next,hit]
  cases sign <;> rfl

end Spec

end JsProof.Objects.Intl.Duration.Render

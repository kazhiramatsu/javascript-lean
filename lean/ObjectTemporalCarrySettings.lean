import ObjectTemporalResolutionUnit
import ObjectTemporalPrecisionDelta

/-!
Read two explicit unit settings and an optional numeric increment.
Validate the group and ordering after reading the primitive options.
Zero distance from a boundary fixes the choice in all rounding modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Carry
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode Civil orient direction)
open Precision (Settings Fields)

structure Params where
  largest : Text
  smallest : Text
  mode : Text
  amount : Option Nat
  deriving Repr, Lean.ToExpr

def Params.fields (p : Params) : Fields :=
  ⟨some p.smallest,p.amount.map Number.ofNat,some p.mode⟩

structure Config where
  large : Measure
  settings : Settings
  deriving Lean.ToExpr, Repr

def Params.read (p : Params) (family : Family) : Option Config := do
  let g ← UnitOrder.group family
  let large ← UnitOrder.accepted g p.largest
  let cfg ← p.fields.check family
  guard (g.contains cfg.unit && decide (Observed.rank large ≤ Observed.rank cfg.unit))
  return ⟨large,cfg⟩

structure Valid (p : Params) (f : Family) (c : Config) : Prop where
  plan : ∃ g, Options.readOrder .difference f = some (Options.diff g) ∧
    g.contains c.large = true ∧ g.contains c.settings.unit = true
  large : Options.unitName p.largest = some c.large
  small : Options.unitName p.smallest = some c.settings.unit
  rounding : Rounding.readMode p.mode = some c.settings.mode
  inputs : Precision.Accepted p.fields f c.settings
  ordered : Observed.rank c.large ≤ Observed.rank c.settings.unit

theorem parsed {p : Params} {f c} (ok : p.read f = some c) : Valid p f c := by
  unfold Params.read at ok
  obtain ⟨g,plan,ok⟩ := Exact.next ok
  obtain ⟨large,name,ok⟩ := Exact.next ok
  obtain ⟨cfg,valid,ok⟩ := Exact.next ok
  obtain ⟨_,ordered,ok⟩ := Exact.next ok
  cases ok
  obtain ⟨l,left⟩ := UnitOrder.recognized name
  obtain ⟨right,cmp⟩ := Bool.and_eq_true_iff.mp (Resolution.guard_true ordered)
  have accepted := Precision.accepted valid
  exact ⟨⟨g,UnitOrder.order plan,left,right⟩,l,accepted.unit,accepted.mode,accepted,
    of_decide_eq_true cmp⟩

theorem choice_exact (m : Mode) (back : Bool) (q k : Int) :
    (m.unsigned back).choose q 0 k = q := by
  rfl

end JsProof.Objects.Temporal.Carry

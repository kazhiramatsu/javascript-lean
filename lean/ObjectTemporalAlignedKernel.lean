import ObjectTemporalAlignedWindow

/-!
An exact difference in one larger unit has no residual to round.
The retained year, month or week fixes the first endpoint even when
a smaller field is zero. Both readings of the sign are explicit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Aligned
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode Civil orient direction)
open Precision (Settings Fields)
open Carry (Params Config)
open Rounding (gap suitable Shift)

def shape (since : Bool) (c : Config) (a b : Payload) (d : Duration) := do
  let u := c.large
  let v := c.settings.unit
  let q := unitCount u d
  guard (allowed a.family u v && decide (q ≠ 0 ∧ d = singleton u q))
  let x ← Rounding.civil a
  let y ← Rounding.civil b
  interval x y u v (orient since q) c.settings.increment

structure ExactUnit (since : Bool) (c : Config) (a b : Payload) (d : Duration) : Prop where
  units : allowed a.family c.large c.settings.unit = true
  nonzero : unitCount c.large d ≠ 0
  single : d = singleton c.large (unitCount c.large d)
  window : ∃ x y e, Rounding.civil a = some x ∧ Rounding.civil b = some y ∧
    Interval x y c.large c.settings.unit (orient since (unitCount c.large d))
      c.settings.increment e

theorem exactUnit {since c a b d e} (h : shape since c a b d = some e) :
    ExactUnit since c a b d := by
  unfold shape at h
  dsimp only at h
  obtain ⟨_,v,h⟩ := Exact.next h
  obtain ⟨x,start,h⟩ := Exact.next h
  obtain ⟨y,stop,h⟩ := Exact.next h
  obtain ⟨units,info⟩ := Bool.and_eq_true_iff.mp (Resolution.guard_true v)
  obtain ⟨nz,single⟩ := of_decide_eq_true info
  exact ⟨units,nz,single,⟨x,y,e,start,stop,endpoint h⟩⟩

def compute (since : Bool) (p : Params) (a b : Payload) : Option Duration := do
  guard (decide (a.family = b.family) && ISO.Bounds.refOK a && ISO.Bounds.refOK b)
  let c ← p.read a.family
  let d ← Resolution.raw since a b (Resolution.format a.family c.large .largest)
  let _ ← shape since c a b d
  Resolution.save d

structure Difference (since : Bool) (p : Params) (a b : Payload) (result : Duration) : Prop where
  family : a.family = b.family
  firstDays : ISO.Bounds.refOK a = true ∧ ISO.Bounds.refOK b = true
  rounded : ∃ c d, Carry.Valid p a.family c ∧
    Resolution.Decomposed since a b (Resolution.format a.family c.large .largest) d ∧
    ExactUnit since c a b d ∧ Resolution.Saved d result
  valid : result.valid = true

theorem computed {since p a b result} (ok : compute since p a b = some result) :
    Difference since p a b result := by
  unfold compute at ok
  obtain ⟨_,g,ok⟩ := Exact.next ok
  obtain ⟨c,inputs,ok⟩ := Exact.next ok
  obtain ⟨d,fields,ok⟩ := Exact.next ok
  obtain ⟨e,w,ok⟩ := Exact.next ok
  have pass := Resolution.guard_true g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  have saved := Resolution.saved ok
  exact ⟨pass.1.1,⟨pass.1.2,pass.2⟩,⟨c,d,Carry.parsed inputs,Resolution.decomposed fields,
    exactUnit w,saved⟩,saved.output⟩


/-- One arithmetic certificate suffices for all loop iterations. Every
mode still has to resolve from its own text and the property accesses
and duration allocation are repeated in the caller's current heap. -/
theorem Difference.change {since p a b d} (h : Difference since p a b d)
    {name : Text} {mode} (ok : Rounding.readMode name = some mode) :
    Difference since {p with mode := name} a b d := by
  obtain ⟨c,t,v,parts,exactUnit,saved⟩ := h.rounded
  let cfg := {c with settings := { c.settings with mode := mode }}
  have valid : Carry.Valid {p with mode := name} a.family cfg :=
    ⟨v.plan,v.large,v.small,ok,⟨v.inputs.read,v.inputs.lower,v.inputs.upper,ok,
      v.inputs.unit,v.inputs.divides⟩,v.ordered⟩
  have endpoint : ExactUnit since cfg a b t :=
    ⟨exactUnit.units,exactUnit.nonzero,exactUnit.single,exactUnit.window⟩
  exact ⟨h.family,h.firstDays,⟨cfg,t,valid,parts,endpoint,saved⟩,h.valid⟩

/-- A zero field need not mean that the *date duration* is zero.
With a one-week difference, day rounding has r1 = 0, r2 = 1.
The obsolete origin shortcut puts the destination seven days into
an eight-day interval. Keeping the existing week gives zero progress. -/
theorem retained_week :
    let x : Civil := ⟨⟨1970,1,1⟩,{}⟩
    let y : Civil := ⟨⟨1970,1,8⟩,{}⟩
    (singleton .week 1).days = 0 ∧ (singleton .week 1).weeks = 1 ∧
    interval x y .week .day 1 1 = some (8*nsPerDay) ∧
    (Mode.halfExpand.unsigned false).choose 0 (y.epoch - x.epoch)
      (8*nsPerDay - y.epoch) = 1 ∧
    (Mode.halfExpand.unsigned false).choose 0 (y.epoch - y.epoch)
      (8*nsPerDay - y.epoch) = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Objects.Temporal.Aligned

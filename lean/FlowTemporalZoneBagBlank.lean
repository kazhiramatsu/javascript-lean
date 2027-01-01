import FlowTemporalZoneBagPeer
import FlowTemporalCivilDifference

/-!
The relation for exact hour differences determines a unique signed
duration, including times before the epoch. A blank check dispatches
the inherited getter with the actual duration receiver and verifies
its internal slot before inspecting the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}


theorem difference_iff : difference k p n = some dur ↔
    Exact.Result (decide (k = .since)) .hour (.zonedUTC p.n) (.zonedUTC n) dur := by
  refine ⟨Exact.computed,?_⟩
  intro given
  obtain ⟨f,scale,witness⟩ := given.chosen
  change some (Exact.Scale.fixed .hours) = some f at scale
  cases scale
  cases witness with
  | fixed first second fields =>
    change some p.n = _ at first
    change some n = _ at second
    cases first
    cases second
    exact TemporalCivilOrder.display_iff.mpr fields

def readBlank (r : Realm) (i : ObjectId) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq
    (TemporalYearComposition.get ⟨r,10,10⟩ i (key "blank") (.primitive (.flag true))) <|
    .read fun w => ensure (w.slots i .duration &&
      decide (resultBlank w i = some (.primitive (.flag true))))

theorem blank_iff : Runs sys (readBlank r i) w () t ↔ Blank w i ∧ w = t := by
  rw [readBlank,TemporalTransferComposition.reads TemporalYearComposition.get_iff,
    Runs.read_iff,ensure_iff,Bool.and_eq_true,decide_eq_true_eq]
  unfold Blank
  cases slot : w.slots i .duration with
  | false =>
    rw [enter,Gate.allows,carries,slot]
    exact ⟨fun bad => (by cases bad.2.1.1),fun bad => by cases bad.1.2⟩
  | true =>
    rw [Objects.Temporal.accepted slot,and_iff_right rfl]
    cases resultBlank w i with
    | none =>
      exact ⟨fun bad => (by cases bad.2.1),fun bad => by cases bad.1.2⟩
    | some v =>
      constructor
      · rintro ⟨seen,eq,same⟩
        cases eq
        exact ⟨⟨seen,rfl⟩,same⟩
      · rintro ⟨⟨seen,eq⟩,same⟩
        cases eq
        exact ⟨seen,rfl,same⟩

end JsProof.Test262.TemporalZoneBagComposition

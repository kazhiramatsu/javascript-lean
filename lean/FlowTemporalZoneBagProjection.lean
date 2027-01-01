import FlowTemporalZoneBagResult
import FlowTemporalFutureGrowth

/-!
World.Created says nothing about the symbol supply. Measure
preserves it, yet a legacy unobserved Duration permits any supply.
This counterexample distinguishes equality of Script acceptance
from equality of all possible concrete post-states.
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
open TemporalTransferComposition (binding binding_iff reads)


theorem measure_supply (ok : Measurement r k p n goal w t) :
    t.symbol = w.symbol ∧ t.heap.nodes.length = w.heap.nodes.length + 1 := by
  obtain ⟨_,_,_,make,_⟩ := ok
  have g := (TemporalFutureComposition.creation make).2
  exact ⟨g.supply,g.size⟩

theorem retag (old : Measured r k p n w t .completes) (s : SymbolId) :
    Measured r k p n w {t with symbol := s} .completes := by
  cases old with
  | plain result made => exact .plain result made

theorem legacy_variation (ok : Measurement r k p n .completes w t) :
    Measured r k p n w {t with symbol := w.symbol + 1} .completes ∧
    ¬Measurement r k p n .completes w {t with symbol := w.symbol + 1} :=
  ⟨retag (measured ok) _,fun other => Nat.succ_ne_self _ (measure_supply other).1⟩

theorem witness (w : World S) (r : Realm) :
    let p : Point := ⟨"epoch",0,[85,84,67],none⟩
    ∃ t, Measurement r .since p 0 .completes w t ∧
      Measured r .since p 0 w {t with symbol := w.symbol + 1} .completes ∧
      ¬Measurement r .since p 0 .completes w {t with symbol := w.symbol + 1} := by
  intro p
  have ok : difference .since p 0 = some {} := by rfl
  obtain ⟨i,t,made,_⟩ := World.created w r.prototype (v:=.duration {}) (Exact.computed ok).valid
  have run : Measurement r .since p 0 .completes w t := ⟨_,i,ok,made,.plain⟩
  exact ⟨t,run,legacy_variation run⟩

end JsProof.Test262.TemporalZoneBagComposition

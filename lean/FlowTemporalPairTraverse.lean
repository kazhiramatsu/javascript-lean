import FlowTemporalPairLoop
import FlowTemporalPairSampleImage
import FlowTemporalPairOutput

/-!
Join outer iterator results, the three destructuring traversals,
the sample differences, and the optional ISO comparisons in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalTraversal (readValues opened)
open TemporalDay (Extension same)
open TemporalPair (Full Stored)
variable {ys : List (Entry Slot)}

def turn (r : Host) (c : Context) : TemporalTraversal.Step (Entry Slot) S :=
  fun y w a => do
    let m := readValues r y.item.values w
    let (u,h) ← samples r c y.item m a
    tailImage r c y.item u h

theorem models (strict : Bool) (target : Object)
    (full : Full r c.p w) (seen : ∀ y ∈ ys, Stored r c a y w) :
    TemporalTraversal.Models (iteration strict r c target) (turn r c) ys w a := by
  intro y mem start slots before
  have row := (seen y mem).keep before
  have current := full.keep before.kept
  obtain ⟨steps,ex⟩ := TemporalTraversal.pattern_exact current.ready row.table slots
  obtain ⟨e,bindings⟩ := TemporalBoundary.block strict target y.item.names
  have plus := same ex slots
  obtain ⟨g,u,h,image,checked,more⟩ := samples_exact bindings (current.ready.keep ex) (row.keep plus)
  have su := plus.trans more
  obtain ⟨t,b,last,ut⟩ := TemporalPair.finish bindings (current.keep su.kept)
    (row.source.keep su) row.both.2.2 (checks_iff.mp checked)
  have final := tail_iff.mpr last
  exact ⟨t,b,Assign.bind_some_iff.mpr ⟨_,image,tail_image final⟩,
    seq_iff.mpr ⟨_,_,steps,choose_iff.mpr
      ⟨e,before_iff.mpr ⟨vars_iff.mpr bindings,choose_iff.mpr
        ⟨g,seq_iff.mpr ⟨u,h,checked,final⟩⟩⟩⟩⟩,su.trans ut⟩

theorem traverse (strict : Bool) (target : Object)
    (full : Full r c.p w) (seen : ∀ y ∈ ys, Stored r c a y w)
    (table : TemporalBoundary.Dense.Table r.prior w i (ys.map Entry.cell)) :
    ∃ t b, opened r Entry.cell (turn r c) ys w a = some (t,b) ∧
      Pass (TemporalMatrixComposition.loop r i Entry.cell (iteration strict r c target) ys) w a t b ∧
      Extension w a t b :=
  TemporalTraversal.opened_exact (models strict target full seen) full.ready.methods table
    (same (World.unchanged _) _)

end JsProof.Test262.TemporalPairComposition

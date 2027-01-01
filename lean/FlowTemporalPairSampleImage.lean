import FlowTemporalPairChecks
import FlowTemporalTraversePattern
import FlowTemporalDistanceAllocation

/-!
Compute the worlds at the two sample calls by traversing the
destructured fields and following the allocation order of each call.
The second read starts at the world after the year difference.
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

open TemporalDay (Extension same)
open TemporalPair
open TemporalTraversal (readValues pattern_exact)
open TemporalDistanceComposition (output output_exact)

def samples (r : Host) (c : Context) (s : Slot) (w : World S) (a : Calendars) :
    Option (World S × Calendars) := do
  let u := readValues r (s.row.years.values c) w
  let (v,l) ← output r c (s.row.years.call year) s.second s.row.years.amount u a
  let m := readValues r (s.row.months.values c) v
  output r c (s.row.months.call month) s.second s.row.months.amount m l

theorem samples_exact {item : Entry Slot}
    (outer : TemporalBoundary.Block strict target item.item.bindings e)
    (ready : TemporalMatrix.Ready r c.p w) (row : Stored r c a item w) :
    ∃ g t b, samples r c item.item w a = some (t,b) ∧
      Pass (checks strict r c item.item target e g) w a t b ∧ Extension w a t b := by
  let ym := c.p.kind == .yearMonth
  let x := item.item.row.years
  let z := item.item.row.months
  obtain ⟨step,wu⟩ := pattern_exact ready row.years a
  have years := (TemporalMatrixComposition.pattern_iff.mp step).1
  rw (occs := .pos [1]) [Locals.values] at years
  have uv := same wu a
  obtain ⟨i,v,h,call₁,first⟩ := called outer (ready.live.keep wu) (row.source.keep uv) row.both.1
  have wv := uv.trans first
  obtain ⟨next,vm⟩ := pattern_exact (ready.keep wv.kept) (row.months.keep wv.kept) h
  have months := (TemporalMatrixComposition.pattern_iff.mp next).1
  rw (occs := .pos [1]) [Locals.values] at months
  have wm := wv.trans (same vm h)
  obtain ⟨j,t,b,call₂,second⟩ := called outer (ready.live.keep wm.kept) (row.source.keep wm) row.both.2.1
  obtain ⟨init,read₁⟩ := Locals.first strict ym target x i
  obtain ⟨held,write,read₂⟩ := Locals.second strict ym target x z i j
  refine ⟨_,t,b,?_,choose_iff.mpr ⟨i,seq_iff.mpr ⟨v,h,years_iff.mpr
    ⟨_,Locals.openAll strict ym target,
      (outer.read _ _ (.tail _ (.tail _ (.head _)))).1,
      Locals.pattern years (Locals.bind strict ym target x),Locals.unreadable strict ym target x,
      call₁,init,read₁⟩,choose_iff.mpr ⟨j,months_iff.mpr
      ⟨_,(outer.read _ _ (.tail _ (.tail _ (.tail _ (.head _))))).1,
       Locals.pattern months (Locals.change strict ym target x z i),held,call₂,write,rfl,read₂⟩⟩⟩⟩,
    wm.trans second⟩
  exact Assign.bind_some_iff.mpr ⟨_,output_exact call₁.call,output_exact call₂.call⟩

end JsProof.Test262.TemporalPairComposition

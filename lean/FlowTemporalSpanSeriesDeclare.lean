import FlowTemporalSpanSeriesInvoke

/-!
Constructor inputs check their canonical integer arguments. ISO inputs
select the time-only reader or a date reader with a nonzero numeric zone.
Look up the actual constructor or factory before allocating the object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

open TemporalPrecisionComposition (convert converted_iff)
open TemporalDeltaComposition (spawn spawn_iff)

def build : Source → Option Point
  | .ctor input => (convert input).bind fun a =>
      if compatible input a then some a else none
  | .fromISO f text => (Source.fromISO f text).point

private theorem date_read {text : Text} {st : ISO.Bounds.Stamp}
    (read : ISO.Bounds.read f text = some st) (valid : st.valid = true)
    (zone : st.zone ≠ some 0) :
    (Source.fromISO f text).point = some ⟨st.payload,ISO.Bounds.zoneNS st.zone⟩ := by
  have notTime : f ≠ .time := by
    intro eq; subst f
    obtain ⟨_,_,_,_,_,_,_,_,_,prep⟩ := (ISO.Bounds.decoded read).grammar
    cases prep
  suffices (do
      let x ← ISO.Bounds.read f text
      guard (x.valid && decide (x.zone ≠ some 0))
      return Point.mk x.payload (ISO.Bounds.zoneNS x.zone)) =
      some ⟨st.payload,ISO.Bounds.zoneNS st.zone⟩ by
    cases f <;> first | exact this | exact False.elim (notTime rfl)
  rw [read]
  dsimp only [_root_.Bind.bind,Option.bind]
  rw [valid,decide_eq_true zone]
  rfl

theorem built_iff : build src = some a ↔ Built src a := by
  constructor
  · cases src with
    | ctor input =>
      intro h
      obtain ⟨b,eq,h⟩ := Exact.next h
      split at h
      · cases h; exact .ctor (converted_iff.mp eq) (by assumption)
      · cases h
    | fromISO f text => exact fun hit => (built (s := .fromISO f text) hit).1
  · intro h
    cases h with
    | ctor valid same =>
      rw [build,converted_iff.mpr valid,Option.bind_some,ite_eq_left same]
    | time ok => exact TemporalPrecisionComposition.built_iff.mpr ok
    | date hit valid zone => exact date_read hit valid zone

def resolve (strict : Bool) (m : Host) : Source → Code S Unit
  | .ctor input => TemporalWorld.path strict {} m.base.root (m.ctor input.family)
      (.ctor input.family.name)
  | .fromISO f _ => TemporalWorld.path strict {} m.base.root (m.factory f)
      (.method f.name false "from")

theorem resolve_step {out : ObjectId} {tail : Code S ObjectId} :
    Flow.Runs sys (seq (resolve strict m src) tail) w out t ↔
      Path strict m w src ∧ Flow.Runs sys tail w out t := by
  cases src <;> rw [resolve,Path,TemporalWorld.path_step]

def initial (strict : Bool) (ctx : Context) (m : Host) (src : Source) : Code S ObjectId :=
  seq (ensure (decide (src.family = ctx.family))) <| seq (resolve strict m src) <|
    (pick (build src)).bind (spawn m.base)

theorem initial_iff : Flow.Runs sys (initial strict ctx m src) w i t ↔
    src.family = ctx.family ∧ Path strict m w src ∧ ∃ a, Built src a ∧ Created m.base w a i t := by
  rw [initial,test_step,decide_eq_true_eq,resolve_step,Flow.Runs.bind_iff]
  refine and_congr_right' (and_congr_right' ⟨?_,?_⟩)
  · rintro ⟨_,_,read,create⟩
    obtain ⟨eq,rfl⟩ := pick_iff.mp read
    exact ⟨_,built_iff.mp eq,spawn_iff.mp create⟩
  · rintro ⟨_,ok,made⟩
    exact ⟨_,_,pick_iff.mpr ⟨built_iff.mpr ok,rfl⟩,spawn_iff.mpr made⟩

end JsProof.Test262.TemporalSpanSeriesComposition

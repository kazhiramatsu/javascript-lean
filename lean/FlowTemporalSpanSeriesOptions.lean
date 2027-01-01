import FlowTemporalSpanSeriesCompute

/-!
Read the live options object in the order selected by the receiver family.
Validate each access separately before resolving largestUnit and the rounding settings.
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

open TemporalPrecisionComposition (inspect inspect_iff)
variable {fields : Request} {step : Step} {plan more : List Step}

def probe (i : ObjectId) (bag : Bag) (a : Request) (step : Step) : Code S Unit :=
  seq (inspect i bag step) (ensure (ready a step))

theorem probe_iff : Flow.Runs sys (probe i bag fields step) w () t ↔
    Inspect w i bag step ∧ ready fields step = true ∧ w = t := by
  rw [probe,seq_iff]
  constructor
  · rintro ⟨_,get,check⟩
    obtain ⟨found,rfl⟩ := inspect_iff.mp get
    exact ⟨found,ensure_iff.mp check⟩
  · exact fun ⟨found,more⟩ => ⟨_,inspect_iff.mpr ⟨found,rfl⟩,ensure_iff.mpr more⟩

def scan (i : ObjectId) (bag : Bag) (a : Request) (plan : List Step) : Code S Unit :=
  Flow.Series.compile (probe i bag a) plan

theorem scan_iff : Flow.Runs sys (scan i bag fields plan) w () t ↔
    Trace w i bag fields plan ∧ w = t := by
  induction plan with
  | nil =>
    rw [scan,Flow.Series.empty]
    exact (and_iff_right TemporalSpanSeries.Trace.done).symm
  | cons p ps ih =>
    rw [scan,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,tail⟩
      obtain ⟨got,accepted,rfl⟩ := probe_iff.mp first
      obtain ⟨more,same⟩ := ih.mp tail
      exact ⟨.more got accepted more,same⟩
    · rintro ⟨run,rfl⟩
      cases run with
      | more got accepted rest =>
        exact ⟨_,probe_iff.mpr ⟨got,accepted,rfl⟩,ih.mpr ⟨rest,rfl⟩⟩

theorem scan_append :
    TemporalWorld.Trace (scan i bag fields (plan ++ more)) w () t ↔
      ∃ v, TemporalWorld.Trace (scan i bag fields plan) w () v ∧
        TemporalWorld.Trace (scan i bag fields more) v () t :=
  Flow.Series.trace_append

theorem positive (hit : read bag f = some s) : 1 ≤ s.last.increment := by
  obtain ⟨_,_,ok⟩ := explain hit
  exact ok.settings.precision.lower

def readPlan (i : ObjectId) (bag : Bag) (f : Family) : Code S Unit :=
  match request bag, Options.readOrder .difference f with
  | some a,some steps => scan i bag a steps
  | _,_ => .blocked "unsupported difference options"

theorem read_plan_iff (hit : read bag f = some s) :
    Flow.Runs sys (readPlan i bag f) w () t ↔ ReadOptions w i bag f s ∧ w = t := by
  obtain ⟨a,steps,good⟩ := explain hit
  rw [readPlan,good.raw,good.plan_eq]
  change Flow.Runs sys (scan i bag a steps) _ () _ ↔ _
  rw [scan_iff]
  refine and_congr_left' ⟨fun run => ⟨_,_,good,run⟩,?_⟩
  rintro ⟨a',steps',ok,run⟩
  cases Option.some.inj (good.raw.symm.trans ok.raw)
  cases Option.some.inj (good.plan_eq.symm.trans ok.plan_eq)
  exact run

def settings (i : ObjectId) (bag : Bag) (f : Family) : Code S Units :=
  seq (readPlan i bag f) <| match read bag f with
  | none => .blocked "invalid difference increments"
  | some s => .done s

theorem settings_iff :
    Flow.Runs sys (settings i bag f) w s t ↔
    read bag f = some s ∧ ReadOptions w i bag f s ∧ w = t := by
  rw [settings,seq_iff]
  constructor
  · rintro ⟨_,run,out⟩
    cases h : read bag f <;> rw [h] at out <;> cases out
    exact ⟨rfl,(read_plan_iff h).mp run⟩
  · rintro ⟨hit,read,rfl⟩
    rw [hit]
    exact ⟨_,(read_plan_iff hit).mpr ⟨read,rfl⟩,.done⟩

end JsProof.Test262.TemporalSpanSeriesComposition

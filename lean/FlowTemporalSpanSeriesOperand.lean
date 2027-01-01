import FlowTemporalSpanSeriesResult

/-!
Slots record the payload alone. Offsets carried by references are separate
inputs to a single operation. Text operands compute their own offsets.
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

open TemporalPrecision (get)
open TemporalInvalidComposition (ready ready_iff)
open TemporalPrecisionComposition (built_iff)
variable {offset : Int}

theorem offset_unobserved (held : Held r w a i) (new : Int) :
    Held r w ⟨a.payload,new⟩ i := ⟨held.ready,held.slot⟩

def fetch (r : Realm) (i : ObjectId) (offset : Int) : Code S Point :=
  .read fun w => (pick (w.internal i)).bind fun p =>
    seq (ready r p.family i) (.done ⟨p,offset⟩)

theorem fetch_iff : Flow.Runs sys (fetch r i offset) w a t ↔
    Held r w a i ∧ a.offset = offset ∧ w = t := by
  rw [fetch,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,rest⟩
    obtain ⟨hit,rfl⟩ := pick_iff.mp read
    obtain ⟨_,got,done⟩ := seq_iff.mp rest
    obtain ⟨ok,rfl⟩ := ready_iff.mp got
    cases done
    exact ⟨⟨ok,hit⟩,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨_,_,pick_iff.mpr ⟨ok.slot,rfl⟩,seq_iff.mpr ⟨_,ready_iff.mpr ⟨ok.ready,rfl⟩,.done⟩⟩

def readOperand (r : Realm) (loc : Env ObjectId) (offset : Int) :
    Operand → Code S (V × Point)
  | .ref key => (pick (get key loc)).bind fun j =>
      (fetch r j offset).bind fun b => .done (.object j,b)
  | .text text => (pick (TemporalPrecisionComposition.value (.fromDate text))).bind
      fun b => .done (.primitive (.text text),b)

def Aligned (arg : Operand) (b : Point) (offset : Int) :=
  ∀ key, arg = .ref key → b.offset = offset

theorem operand_iff :
    Flow.Runs sys (readOperand r loc offset arg) w (value,b) t ↔
      ValueOf r w loc arg value b ∧ Aligned arg b offset ∧ w = t := by
  cases arg with
  | ref key =>
    rw [readOperand,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,read,rest⟩
      obtain ⟨hit,rfl⟩ := pick_iff.mp read
      obtain ⟨_,_,get,done⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨slot,eq,rfl⟩ := fetch_iff.mp get
      cases done
      exact ⟨.ref hit slot,fun _ _ => eq,rfl⟩
    · rintro ⟨ref,linked,rfl⟩
      cases ref with
      | ref hit slot =>
        exact ⟨_,_,pick_iff.mpr ⟨hit,rfl⟩,Flow.Runs.bind_iff.mpr ⟨_,_,
          fetch_iff.mpr ⟨slot,linked key rfl,rfl⟩,.done⟩⟩
  | text text =>
    rw [readOperand,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,read,done⟩
      obtain ⟨hit,rfl⟩ := pick_iff.mp read
      cases done
      exact ⟨.text (built_iff.mp hit),(fun _ h => nomatch h),rfl⟩
    · rintro ⟨got,_,rfl⟩
      cases got with
      | text valid => exact ⟨_,_,pick_iff.mpr ⟨built_iff.mpr valid,rfl⟩,.done⟩

end JsProof.Test262.TemporalSpanSeriesComposition

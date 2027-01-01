import FlowTemporalWrongPrefix

/-!
Only the day/year branches reach GetTemporalOverflowOption. A missing
clock or time-zone input is rejected before the options object is
inspected. A supplied overflow value must be a text value accepted by
the common option reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


def overflow : V → Code S Unit
  | .primitive .undef => .done ()
  | .object i =>
    (TemporalWorld.load i (key "overflow")).bind fun x =>
      match x with
      | .primitive (.text text) => ensure (decide (Options.read false text .overflow = .next))
      | _ => .blocked "expected an overflow string"
  | _ => .blocked "unexpected overflow options"

theorem overflow_iff : Runs sys (overflow opt) w () t ↔ Overflow w opt ∧ w = t := by
  constructor
  · intro run
    cases opt with
    | primitive d =>
      cases d <;> cases run
      exact ⟨.omitted rfl,rfl⟩
    | symbol => cases run
    | object i =>
      obtain ⟨x,_,got,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨slot,rfl⟩ := TemporalWorld.load_iff.mp got
      cases x with
      | primitive d =>
        cases d with
        | text text =>
          obtain ⟨ok,rfl⟩ := ensure_iff.mp rest
          exact ⟨.present rfl slot (of_decide_eq_true ok),rfl⟩
        | _ => cases rest
      | _ => cases rest
  · rintro ⟨ok,rfl⟩
    cases ok with
    | omitted => exact .done
    | present _ slot valid =>
      exact Runs.bind_iff.mpr ⟨_,_,TemporalWorld.load_iff.mpr ⟨slot,rfl⟩,
        ensure_iff.mpr ⟨decide_eq_true valid,rfl⟩⟩

def missing (opt : V) : Target → Code S Unit
  | .time => ensure (TemporalTypes.timeKeys.all fun k => (TemporalTypes.lookup k []).isNone)
  | .zonedDateTime => ensure (TemporalTypes.lookup .timeZone []).isNone
  | .date | .yearMonth | .dateTime =>
    seq (overflow opt) (ensure (TemporalTypes.lookup .year []).isNone)
  | .monthDay => seq (overflow opt) (ensure (TemporalTypes.lookup .day []).isNone)

theorem missing_iff :
    Runs sys (missing opt target) w () t ↔ Missing w opt target ∧ w = t := by
  constructor
  · intro run
    cases target with
    | time => exact ⟨.clock rfl,(ensure_iff.mp run).2⟩
    | zonedDateTime => exact ⟨.zone zoned rfl,(ensure_iff.mp run).2⟩
    | _ =>
      obtain ⟨_,read,after⟩ := seq_iff.mp run
      obtain ⟨valid,rfl⟩ := overflow_iff.mp read
      exact ⟨TemporalWrong.missing _ valid,(ensure_iff.mp after).2⟩
  · rintro ⟨stop,rfl⟩
    cases stop with
    | clock | zone => exact ensure_iff.mpr ⟨rfl,rfl⟩
    | year which valid _ =>
      rcases which with rfl | rfl | rfl <;>
        exact seq_iff.mpr ⟨_,overflow_iff.mpr ⟨valid,rfl⟩,ensure_iff.mpr ⟨rfl,rfl⟩⟩
    | day valid _ => exact seq_iff.mpr ⟨_,overflow_iff.mpr ⟨valid,rfl⟩,ensure_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.TemporalWrongComposition

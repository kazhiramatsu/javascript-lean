import FlowTemporalDurationGraphObserve

/-!
A conversion reads or parses a duration and allocates a fresh object carrying
that duration. Copying keeps the original slot and gives a distinct identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationGraphComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Make Stored Ambient Expect Observed Converted Invocation Epoch
  epoch getter Left Compared Env)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}

open TemporalDurationOperand (Copy)

def allocate (r : Realm) (d : Duration) : Code S (Duration × ObjectId) :=
  (make r (.duration d)).bind fun i => .done (d,i)

theorem allocate_iff {given : Duration} :
    Flow.Runs sys (allocate r given) w (d,j) t ↔ given = d ∧ Make r w (.duration d) j t := by
  rw [allocate,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ok,done⟩
    cases done
    exact ⟨rfl,make_iff.mp ok⟩
  · rintro ⟨rfl,ok⟩
    exact ⟨_,_,make_iff.mpr ok,.done⟩

def copy (r : Realm) (i : ObjectId) : Code S (Duration × ObjectId) :=
  .read fun w => match w.internal i with
    | some (.duration d) => seq (stored r i (.duration d)) (allocate r d)
    | _ => .blocked "expected a live duration"

theorem copy_iff : Flow.Runs sys (copy r i) w (d,j) t ↔
    Stored r w i (.duration d) ∧ Make r w (.duration d) j t := by
  rw [copy,Flow.Runs.read_iff]
  constructor
  · intro run
    cases hit : w.internal i <;> rw [hit] at run
    · cases run
    rename_i x
    cases x <;> try (cases run; done)
    obtain ⟨_,read,make⟩ := seq_iff.mp run
    obtain ⟨held,rfl⟩ := stored_iff.mp read
    obtain ⟨rfl,made⟩ := allocate_iff.mp make
    exact ⟨held,made⟩
  · rintro ⟨held,made⟩
    rw [held.slot]
    exact seq_iff.mpr ⟨_,stored_iff.mpr ⟨held,rfl⟩,allocate_iff.mpr ⟨rfl,made⟩⟩

theorem copied_iff : Flow.Runs sys (copy r i) w (d,j) t ↔ Copy r w d i j t := by
  rw [copy_iff]
  constructor
  · rintro ⟨held,made⟩
    have ext := made.created.2.2.2.2.2.2
    exact ⟨held,.copy rfl held made,TemporalDurationString.stored made.created,
      held.keep ext,TemporalShiftSeries.distinct held made,ext⟩
  · intro h
    cases h.conversion with
    | string eq => cases eq
    | copy eq _ made => exact ⟨h.input,made⟩

def convert (r : Realm) : V → Code S (Duration × ObjectId)
  | .object i => copy r i
  | .primitive (.text raw) => (pick (DurationLiteral.parse raw)).bind (allocate r)
  | _ => .blocked "unsupported duration argument"

theorem convert_iff : Flow.Runs sys (convert r value) w (d,j) t ↔
    Converted r value d w j t := by
  constructor
  · intro run
    cases value with
    | object i =>
      obtain ⟨held,made⟩ := copy_iff.mp run
      exact .copy rfl held made
    | symbol => cases run
    | primitive atom =>
      cases atom with
      | text raw =>
        rw [convert,Flow.Runs.bind_iff] at run
        obtain ⟨_,_,read,make⟩ := run
        obtain ⟨found,rfl⟩ := pick_iff.mp read
        obtain ⟨rfl,made⟩ := allocate_iff.mp make
        exact .string rfl (TemporalDurationParse.parse_iff.mp found) made
      | _ => cases run
  · intro ok
    cases ok with
    | string eq parsed made =>
      rw [eq,convert,Flow.Runs.bind_iff]
      exact ⟨_,_,pick_iff.mpr ⟨TemporalDurationParse.parse_iff.mpr parsed,rfl⟩,
        allocate_iff.mpr ⟨rfl,made⟩⟩
    | copy eq held made =>
      rw [eq,convert]
      exact copy_iff.mpr ⟨held,made⟩

theorem converted (h : Converted r value d w j t) :
    Make r w (.duration d) j t := by
  cases h <;> assumption

end JsProof.Test262.TemporalDurationGraphComposition

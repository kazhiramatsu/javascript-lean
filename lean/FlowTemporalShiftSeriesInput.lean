import FlowTemporalShiftSeriesContents

/-!
Prepare each property bag and inspect its keys before the conversion.
Duration records and civil records have different key orders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

variable {ks : List Part}

def amount (m : Host) (xs : Bag) : Code S Duration :=
  seq (prepareBag m xs durationKeys) (pick (record xs))

theorem amount_iff : Flow.Runs sys (amount m xs) w d t ↔
    (∃ j, Prepared m xs durationKeys w t j) ∧ Contents xs d := by
  rw [amount,seq_iff]
  constructor
  · rintro ⟨_,bag,read⟩
    obtain ⟨valid,rfl⟩ := pick_iff.mp read
    exact ⟨prepared_iff.mp bag,contents_iff.mp valid⟩
  · exact fun ⟨bag,h⟩ => ⟨_,prepared_iff.mpr bag,pick_iff.mpr ⟨contents_iff.mpr h,rfl⟩⟩

def civil (m : Host) (g : Family) (xs : Bag) : Code S Payload :=
  seq (prepareBag m xs (TemporalTypes.order false g)) <|
    pick (TemporalDefault.fields g false xs TemporalDefault.initial)

theorem civil_iff : Flow.Runs sys (civil m g xs) w x t ↔
    (∃ j, Prepared m xs (TemporalTypes.order false g) w t j) ∧
      TemporalDefault.Regulated g false xs TemporalDefault.initial x := by
  rw [civil,seq_iff]
  constructor
  · rintro ⟨_,bag,read⟩
    obtain ⟨valid,rfl⟩ := pick_iff.mp read
    exact ⟨prepared_iff.mp bag,regulated_iff.mp valid⟩
  · exact fun ⟨bag,h⟩ => ⟨_,prepared_iff.mpr bag,pick_iff.mpr ⟨regulated_iff.mpr h,rfl⟩⟩

def input (m : Host) : Init → Code S Payload
  | .direct source => pick (TemporalAccessorComposition.convert source)
  | .span s => (pick (span s)).bind fun d => .done (.duration d)
  | .fields g xs => if g = .duration then
      (amount m xs).bind fun d => .done (.duration d)
    else civil m g xs

theorem input_iff : Flow.Runs sys (input m a) w x t ↔ InputStep m w a x t := by
  constructor
  · intro h
    cases a with
    | direct source =>
      obtain ⟨valid,rfl⟩ := pick_iff.mp h
      exact .direct (TemporalAccessorComposition.convert_iff.mp valid)
    | span text =>
      rw [input,Flow.Runs.bind_iff] at h
      obtain ⟨_,_,read,done⟩ := h
      obtain ⟨ok,rfl⟩ := pick_iff.mp read
      cases done
      exact .span (span_iff.mp ok).1 (span_iff.mp ok).2
    | fields g xs =>
      rw [input] at h
      by_cases duration : g = .duration
      · subst g
        rw [ite_eq_left rfl,Flow.Runs.bind_iff] at h
        obtain ⟨_,_,read,done⟩ := h
        cases done
        obtain ⟨⟨_,prepared⟩,ok⟩ := amount_iff.mp read
        exact .duration prepared ok
      · rw [ite_eq_right duration] at h
        obtain ⟨⟨_,prepared⟩,ok⟩ := civil_iff.mp h
        exact .civil duration prepared ok
  · intro h
    cases h with
    | direct ok =>
      rw [input]
      exact pick_iff.mpr ⟨TemporalAccessorComposition.convert_iff.mpr ok,rfl⟩
    | span valid good =>
      rw [input,Flow.Runs.bind_iff]
      exact ⟨_,_,pick_iff.mpr ⟨span_iff.mpr ⟨valid,good⟩,rfl⟩,.done⟩
    | duration prepared ok =>
      rw [input,ite_eq_left rfl,Flow.Runs.bind_iff]
      exact ⟨_,_,amount_iff.mpr ⟨⟨_,prepared⟩,ok⟩,.done⟩
    | civil other prepared ok =>
      rw [input,ite_eq_right other]
      exact civil_iff.mpr ⟨⟨_,prepared⟩,ok⟩

theorem input_extends (ok : InputStep m w a x t) : w.extendsHeap t := by
  cases ok with
  | direct | span => exact World.unchanged _
  | duration prepared _ | civil _ prepared _ => exact prepared.extension

end JsProof.Test262.TemporalShiftSeriesComposition

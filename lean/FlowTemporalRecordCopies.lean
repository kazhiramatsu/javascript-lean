import FlowTemporalRecordRead

/-!
The direct conversion shares the original input world. Member calls
allocate a copy. In the comparison case, allocate the record result,
and only then copy a following operand from its own evaluated payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRecordComposition
open Objects Objects.Temporal TemporalRecord
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalid (Site Realm Fixture Attempt Operand Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalInfinity (Sequence)
open GeneratorMeta (V key ascii)
open Values (Text Datum)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z y m : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
  {helpers strict : Bool} {p : TemporalRecord.Program} {a : Attempt} {b : Option Fixture}
  {step : TemporalRecord.Step} {answer : ISO.Result} {test : Assertion}

open TemporalTextComposition (freshValue fresh_iff fresh_preserves)

def copies (r : Realm) (val : ISO.Reading) (b : Option Fixture) : Attempt → Code S Unit
  | .direct => .done ()
  | .receiver | .compare false _ => freshValue r val
  | .compare true x => seq (freshValue r val) <|
      (pick (other b x)).bind fun data => freshValue r ⟨data,.utc⟩
  | .offset _ | .plainTimeBag => .blocked "no record copy for this operation"

theorem copies_iff : Runs sys (copies r val b a) w () t ↔ Copies r w val b a t := by
  constructor
  · intro h
    cases a with
    | direct => rw [copies] at h; cases h; exact .direct
    | receiver => exact .member (fresh_iff.mp h)
    | compare first x =>
      cases first with
      | false => exact .second (fresh_iff.mp h)
      | true =>
        rw [copies,seq_iff] at h
        obtain ⟨_,one,next⟩ := h
        obtain ⟨_,_,mid,two⟩ := Runs.bind_iff.mp next
        obtain ⟨data,rfl⟩ := pick_iff.mp mid
        exact .first (fresh_iff.mp one) data (fresh_iff.mp two)
    | offset | plainTimeBag => rw [copies] at h; cases h
  · intro h
    cases h with
    | direct => exact .done
    | member fresh | second fresh => exact fresh_iff.mpr fresh
    | first one data two =>
      exact seq_iff.mpr ⟨_,fresh_iff.mpr one,
        Runs.bind (pick_iff.mpr ⟨data,rfl⟩) (fresh_iff.mpr two)⟩

theorem copies_frame (h : Copies r w val b a t) : w.extendsHeap t := by
  cases h with
  | direct => exact World.unchanged _
  | member fresh | second fresh => exact fresh_preserves fresh
  | first one _ two => exact World.append (fresh_preserves one) (fresh_preserves two)

def intake (r : Realm) (s : Site) (b : Option Fixture) (i j : ObjectId) (xs : Bag)
    (id : Text) (a : Attempt) : Code S ISO.Reading :=
  seq (entry r s b i j a) <| (convert j s.family xs id).bind fun val =>
    seq (copies r val b a) (.done val)

def Prepared (r : Realm) (s : Site) (b : Option Fixture) (i j : ObjectId) (xs : Bag)
    (id : Text) (a : Attempt) (w : World S) (val : ISO.Reading) (z : World S) :=
  ∃ u, Entry r s b w i j a u ∧ TemporalRecord.Read u j s.family xs id ∧
    Decoded s.family xs val ∧ Copies r u val b a z

theorem intake_iff : Runs sys (intake r s b i j xs id a) w val z ↔
    Prepared r s b i j xs id a w val z := by
  rw [intake,seq_iff]
  constructor
  · rintro ⟨_,inbound,tail⟩
    obtain ⟨_,_,converted,rest⟩ := Runs.bind_iff.mp tail
    obtain ⟨got,good,rfl⟩ := convert_iff.mp converted
    obtain ⟨_,copy,done⟩ := seq_iff.mp rest
    cases done
    exact ⟨_,entry_iff.mp inbound,got,good,copies_iff.mp copy⟩
  · rintro ⟨_,inbound,got,good,copy⟩
    exact ⟨_,entry_iff.mpr inbound,Runs.bind (convert_iff.mpr ⟨got,good,rfl⟩)
      (seq_iff.mpr ⟨_,copies_iff.mpr copy,.done⟩)⟩

theorem intake_frame (h : Prepared r s b i j xs id a w val z) : w.extendsHeap z := by
  obtain ⟨_,enter,_,_,made⟩ := h
  exact World.append (entry_frame enter) (copies_frame made)

end JsProof.Test262.TemporalRecordComposition

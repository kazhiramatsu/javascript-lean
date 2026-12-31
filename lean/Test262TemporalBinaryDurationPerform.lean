import Test262TemporalBinaryDurationOutcome

/-!
Construct the call outcome for an arbitrary retained row in any extension of the initial heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {r : Realm} {i j k fn : ObjectId}
  {a : Bag} {d b : Duration} {x y : V} {strict sub : Bool} {s : Text} {m : Method}

variable {want : Option Text} {row : Row}

theorem arithmetic (strict : Bool) (h : Global r fn (.arithmetic sub) w)
    (obj : Prepared r fn w (input a) (.object j)) (good : Converted a d)
    (ok : operation (.arithmetic sub) want d = true) :
    ∃ z, Outcome strict r w j a d (.arithmetic sub) want z ∧ w.extendsHeap z := by
  unfold operation at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨u,start,ext⟩ := prepare h obj good ok.1
  have valid := ok.2
  cases eq : calculate sub d with
  | none => rw [eq] at valid; cases valid
  | some out =>
    have done := BinaryDuration.balanced eq
    rw [eq] at valid
    cases out with
    | none =>
      cases want with
      | some => cases valid
      | none =>
        obtain ⟨z,caught,more⟩ := TemporalInvalid.caught (h.more ext).live
        exact ⟨z,.range start done caught,World.append ext more⟩
    | some y =>
      cases want with
      | none => cases valid
      | some s =>
        have display : Displays y s := BinaryDuration.displayed valid
        obtain ⟨_,_,proof⟩ := done.step
        cases proof with
        | value _ saved =>
          obtain ⟨k,z,made,held,more⟩ := TemporalRound.create r u (p := point y) saved.output
          have last := World.append ext more
          have print := printResult strict ((h.more last).format rfl) held display
          exact ⟨z,.sum start done made print,last⟩

theorem perform (strict : Bool) (h : Global r fn m w)
    (obj : Prepared r fn w (input a) (.object j)) (good : Converted a d)
    (ok : operation m want d = true) :
    ∃ z, Outcome strict r w j a d m want z ∧ w.extendsHeap z := by
  cases m with
  | arithmetic sub => exact arithmetic strict h obj good ok
  | fromBag =>
    cases want with
    | none => cases ok
    | some s =>
      obtain ⟨k,z,made,ext⟩ := convertArg h obj good
      have print := printResult strict ((h.more ext).format rfl) made.held
        (BinaryDuration.displayed (s := s) ok)
      exact ⟨z,.copy made print,ext⟩
  | compare =>
    cases want with
    | some => cases ok
    | none =>
      obtain ⟨z,result,ext⟩ := compareSame h obj good
      exact ⟨z,.compare result,ext⟩
  | clock sub =>
    cases want with
    | some => cases ok
    | none =>
      rw [operation,Bool.and_eq_true] at ok
      obtain ⟨u,start,ext⟩ := prepare h obj good ok.1
      have existsResult : ∃ p, DurationTime.shift (.time {}) sub d = some p := by
        have hit := ok.2
        cases step : DurationTime.shift (.time {}) sub d with
        | none => rw [step] at hit; cases hit
        | some p => exact ⟨p,rfl⟩
      obtain ⟨p,step⟩ := existsResult
      have moved := DurationTime.shifted step
      obtain ⟨k,z,made,held,more⟩ := TemporalRound.create r u (p := ⟨p,0⟩) moved.valid
      exact ⟨z,.time start moved made held,World.append ext more⟩

def Call (strict : Bool) (r : Realm) (m : Method) (i : ObjectId) (row : Row)
    (x : V) (w z : World S) :=
  ∃ j d, x = .object j ∧ Invoke strict r m i j w ∧ Below row.arg d ∧
    Outcome strict r w j row.arg d m row.expect z

theorem call (strict : Bool) (h : Active r fn i m w)
    (obj : Prepared r fn w (input row.arg) x) (ok : accepts m row = true) :
    ∃ z, Call strict r m i row x w z ∧ w.extendsHeap z := by
  obtain ⟨d,below,next⟩ := accepted ok
  obtain ⟨j,rfl,_⟩ := reads h.clean obj below.2.1
  obtain ⟨z,done,ext⟩ := perform strict h.toGlobal obj below.2.1 next
  exact ⟨z,⟨j,d,rfl,invoke strict j h,below,done⟩,ext⟩

end JsProof.Test262.TemporalBinaryDuration

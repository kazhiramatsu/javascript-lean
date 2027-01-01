import Test262TemporalCalendar

/-!
Recover the relational ISO annotation walk in the reverse direction.
A zone is only legal at the start. An initially present calendar on
a not-yet-started walk would invalidate this inversion, so carry the
reachable-state invariant explicitly. The resulting Possible predicate
covers the original common conditions, not the remaining ISO grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarComposition
open Objects Objects.Temporal TemporalCalendar
open TemporalInvalid (Site Fixture Attempt Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V num key)
open Values (Text Datum)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict field : Bool}
  {i j a : ObjectId} {p : TemporalCalendar.Program} {e : TypeErrorInfo} {env : CalendarId.Host}
  {x v : V} {f : Fault} {c : Cell} {cells : List Cell} {step : Attempt}

def reachable (s : ISO.State) : Prop := s.started = false → s.calendar = none

theorem step_inverse {s u : ISO.State} {n : ISO.Note} (ok : reachable s)
    (advance : ISO.step s n = .ok u) : ISO.Continues s n u ∧ reachable u := by
  cases n with
  | zone =>
    obtain ⟨b,c⟩ := s
    cases b with
    | true => cases advance
    | false =>
      have no : c = none := ok rfl
      cases no
      cases advance
      exact ⟨.zone,fun h => by cases h⟩
  | tagged flag k =>
    by_cases name : k = ISO.calendarKey
    · cases name
      obtain ⟨b,c⟩ := s
      cases c with
      | none =>
        cases advance
        exact ⟨.first b flag,fun h => by cases h⟩
      | some prior =>
        cases b with
        | false => cases ok rfl
        | true =>
          cases prior <;> cases flag <;> cases advance
          exact ⟨.repeated,fun h => by cases h⟩
    · cases valid : ISO.keyOK k with
      | false => rw [ISO.step,valid] at advance; cases advance
      | true =>
        rw [ISO.step,valid,ite_eq_right (by decide),ite_eq_right name] at advance
        cases flag with
        | true => cases advance
        | false =>
          cases advance
          exact ⟨.ignored s valid name,fun h => by cases h⟩

theorem walk_inverse {s u : ISO.State} {ns : List ISO.Note} (ok : reachable s)
    (run : ISO.walk s ns = .ok u) : ISO.Accepted s ns u := by
  induction ns generalizing s with
  | nil => cases run; exact .done _
  | cons n ns ih =>
    rw [ISO.walk] at run
    cases h : ISO.step s n with
    | error => rw [h] at run; cases run
    | ok v =>
      obtain ⟨advance,later⟩ := step_inverse ok h
      rw [h] at run
      exact .more advance (ih later run)

theorem inspect_iff {src : Text} {u : ISO.State} :
    ISO.inspect src = .ok u ↔ ∃ ns, ISO.Possible src ns u := by
  constructor
  · intro h
    rw [ISO.inspect] at h
    cases x : src.contains 8722 <;> rw [x] at h <;> try cases h
    cases y : ISO.negativeZero src <;> rw [y] at h <;> try cases h
    cases z : ISO.excess src <;> rw [z] at h <;> try cases h
    cases ns : ISO.notes .date src with
    | none => rw [ns] at h; cases h
    | some list =>
      rw [ns] at h
      exact ⟨list,x,y,z,ns,walk_inverse (fun _ => rfl) h⟩
  · exact fun ⟨_,ok⟩ => ISO.possible ok

end JsProof.Test262.TemporalCalendarComposition

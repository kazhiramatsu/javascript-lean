import Test262RegExpWordResume
import Test262StringMatchIteratorRun

/-! The validation sequence is tied to ordinary heap reads, writes
and allocations. Match validation keeps the compareArray, index
SameValue and input SameValue conditions from the existing harness.
A second exhausted result is available after compareIterator returns. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWord
open Objects
open Strings.WordPattern (Cursor Step Complete done)
open Strings.RegExpIteration (Match)
open StringScripts (World)
open Values (Text)
open ArraySearch (limit)
open StringMatchIterator (Matches validator_iff)

inductive Compared (v : Objects.Value) (g : Bool) (s : Text) :
    Cursor → World → List Match → World → Prop where
  | stop : Applied v g s c h r t → r.item = .undefined → r.after = .completed →
      Compared v g s c h [] t
  | yieldOne : Applied v g s c h r t → r.item = .result actual →
      Matches actual expected → Compared v g s r.after t rest u →
      Compared v g s c h (expected :: rest) u

variable {v : Objects.Value} {c : Cursor} {h : World} {s : Text} {g : Bool}

theorem valid_index (small : s.length ≤ limit) (step : Step g s c r)
    (issued : r.item = .result m) : m.index ≤ limit := by
  obtain ⟨_,_,_,_,first,rfl,_⟩ := step.confirmed issued
  exact Nat.le_trans (Nat.le_of_lt first.atIndex.bound) small

theorem compare (live : Live v c h) (small : s.length ≤ limit) (valid : c.valid g s)
    (steps : Complete g s c xs) :
    ∃ t, Compared v g s c h xs t ∧ Live v .completed t := by
  induction steps generalizing h with
  | stop move final =>
    obtain ⟨t,hit⟩ := applied live small valid move
    have endOfInput := (move.ended final).1
    exact ⟨t,.stop hit final endOfInput,endOfInput ▸ hit.preserved⟩
  | more move result _ ih =>
    obtain ⟨t,hit⟩ := applied live small valid move
    obtain ⟨u,run,kept⟩ := ih hit.preserved move.stable
    exact ⟨u,.yieldOne hit result ((validator_iff (valid_index small move result)).mpr rfl) run,kept⟩

theorem Compared.exact (proof : Compared v g s c h xs t) (small : s.length ≤ limit) :
    Complete g s c xs := by
  induction proof with
  | stop hit no _ => exact .stop hit.matching no
  | yieldOne hit item same _ ih =>
    have eq := (validator_iff (valid_index small hit.matching item)).mp same
    cases eq
    exact .more hit.matching item ih

theorem compare_iff (live : Live v c h) (small : s.length ≤ limit) (valid : c.valid g s) :
    Strings.WordPattern.validate g s c xs = true ↔ ∃ t, Compared v g s c h xs t := by
  rw [Strings.WordPattern.validate_iff small valid]
  constructor
  · intro proof
    obtain ⟨t,run,_⟩ := compare live small valid proof
    exact ⟨t,run⟩
  · rintro ⟨_,run⟩;exact run.exact small

theorem repeated (live : Live v .completed h) (small : s.length ≤ limit) (g : Bool) :
    ∃ w, Applied v g s .completed h done w :=
  applied live small (by trivial) .completed

end JsProof.Test262.RegExpWord

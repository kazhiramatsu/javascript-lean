import ObjectArraySearchMatch

/-!
A TypeError during a scan is an abrupt probe at the final key of
the trace. All preceding probes miss. Preparation failures, including
ToObject of a nullish receiver, are outside this lemma.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch
open Values

variable {S : Type} {q : Query S} {h : Heap S} {p : Nat} {tr : Trail S}

theorem stop_error {got : Completion (Option Value)}
    (eq : q.stop p got = some .typeError) : got = .typeError := by
  cases got with
  | typeError => rfl
  | throwValue => cases eq
  | normal x =>
    cases x with
    | none => cases eq
    | some =>
      rw [Query.stop,decideStep] at eq
      split at eq <;> cases eq

theorem final_key {is : List Nat} {k : Nat} (i : Nat) (last : is.getLast? = some k) :
    (i::is).getLast? = some k := by
  cases is with
  | nil => cases last
  | cons => exact last

theorem Visits.type_error (ran : Visits q h p tr) (err : tr.result = .typeError) :
    ∃ prior pos, Prefix q h p prior pos ∧ pos < q.window.count ∧
      q.atPosition prior pos = some (.typeError,tr.heap) ∧
      tr.keys.getLast? = some (q.window.index pos) := by
  induction ran with
  | done => cases err
  | stop live read stopped =>
    dsimp only at err
    rw [err] at stopped
    rw [stop_error stopped] at read
    exact ⟨_,_,.empty,live,read,rfl⟩
  | more live read miss _ ih =>
    obtain ⟨_,_,prior,inside,got,last⟩ := ih err
    exact ⟨_,_,.more live read (skipped_iff.mp miss) prior,inside,got,final_key _ last⟩

end JsProof.Objects.ArraySearch

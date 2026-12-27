import Test262ForOfArrayRead

/-!
The count and representability checks are sufficient because the
reader fixes the operands and every index has a proved inspection.
A different assertion does not parse. The getter proof checks the
abrupt result, receiver identity and exact number of calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sparse
open Objects.Assign (indexKey)

/-- The sole assertion before the zero counter observes an uncaught
Test262Error from the initial pull. No iteration value is assigned. -/
def Aborted (o : Objects.Object) : Prop :=
  install = some o ∧ Objects.Arrays.lengthOf o = some (1,true) ∧
  o.own (indexKey 0) = some access ∧ Pull .direct o 0 (.raised error,failure o) ∧
  (failure o).extra = [⟨3,receiver,[]⟩] ∧
  ∀ answer state, step .direct o 0 = some (answer,state) → answer = .raised error ∧
    state = failure o

theorem abort_exists : ∃ o, Aborted o := by
  have created : install = some (Objects.Arrays.withLength (empty.put (indexKey 0) access)
      1 true) := rfl
  obtain ⟨len,hit,_⟩ := installed created
  have pull := (getter_difference created).1
  refine ⟨_,created,len,hit,pull,rfl,?_⟩
  intro answer state h
  cases pull.unique (step_iff.mp h)
  exact ⟨rfl,rfl⟩

inductive Proven : Program → Prop
  | all {xs : Slots} :
      xs.length ≤ Objects.Arrays.maxLength → Literal xs o →
      Walk m o 0 (trace xs m 0 xs.length) xs.length →
      callsIn (trace xs m 0 xs.length) = xs.length * width m →
      Proven (.iterate xs m xs.length)
  | caught : Aborted o → Proven (.throwing 0)

def check : Program → Bool
  | .iterate xs _ n => decide (xs.length ≤ Objects.Arrays.maxLength ∧ xs.length = n)
  | .throwing n => decide (n = 0)

theorem check_iff {p} : check p = true ↔ Proven p := by
  constructor
  · intro h
    cases p with
    | iterate xs m n =>
      rw [check] at h
      obtain ⟨small,rfl⟩ := of_decide_eq_true h
      have literal := build small
      exact .all small literal (literal_walk literal small m (Nat.zero_add _)) (trace_count ..)
    | throwing n =>
      rw [check] at h
      have zero : n = 0 := of_decide_eq_true h
      subst n
      obtain ⟨_,failed⟩ := abort_exists
      exact .caught failed
  · intro h
    cases h with
    | all small _ _ _ => rw [check]; exact decide_eq_true ⟨small,rfl⟩
    | caught => rfl

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ read ts = some p ∧ Proven p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ read ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,h⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr h⟩

end JsProof.Test262.ForOf.Sparse

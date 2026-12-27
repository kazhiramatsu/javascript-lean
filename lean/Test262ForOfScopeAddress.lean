import Test262ForOfScopeFresh

/-!
Freshness is an address property. Distinct visits may have equal
values, while still capturing different declarative records.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
/-- Materialize the address stored by each closure. The caller's own
empty activation has no binding for x. -/
def site : List Closure → Nat → Option Address
  | [],_ => none
  | f::_,0 => AsyncNamedScope.get (none::f.env)
  | _::fs,i+1 => site fs i

theorem address_at {xs : List Atom} {i} (valid : i < xs.length)
    (old immutable h) : site (collect old immutable h xs).2 i =
      some (.iteration (h.locals.length+i)) := by
  induction xs generalizing i h with
  | nil => exact False.elim (Nat.not_lt_zero i valid)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have found := ih (Nat.lt_of_succ_lt_succ valid) (h.bind immutable x)
      rw [Memory.bind] at found
      dsimp only at found
      rw [List.length_append,List.length_cons,List.length_nil,Nat.add_assoc,
        Nat.add_comm 1] at found
      exact found

theorem distinct {xs : List Atom} {i j} (vi : i < xs.length) (vj : j < xs.length)
    (ne : i ≠ j) (old immutable h) :
    site (collect old immutable h xs).2 i ≠ site (collect old immutable h xs).2 j := by
  rw [address_at vi,address_at vj]
  intro equal
  have indexes := Address.iteration.inj (Option.some.inj equal)
  exact ne (Nat.add_left_cancel indexes)

/-- A functions-in-the-head observation stays uninitialized even if
every iteration initialized a same-named binding. -/
theorem head_retained (old immutable h xs) :
    Closure.invoke ⟨temporary old true,.probeType⟩ (collect old immutable h xs).1 =
      some .referenceError := (head_tdz ..).2

end JsProof.Test262.ForOf.Lexical

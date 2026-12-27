import Test262AsyncPromiseMixedSyntax

/-!
AggregateError.errors.join('') enumerates source positions. Every participating value must be a string. The result is invariant under reorderings preserving the per-index values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open AsyncPromiseOrder (Rows)
open Values (Text)

def errors (rows : Rows) (index : Nat) : Nat → Option Text
  | 0 => some []
  | n+1 => do
    let .rejected (.scalar (.text text)) ← PromiseMethod.lookup index rows | none
    return text ++ (← errors rows (index+1) n)

inductive Joined (rows : Rows) : Nat → Nat → Text → Prop where
  | nil (i : Nat) : Joined rows i 0 []
  | cons {i n x rest} : PromiseMethod.lookup i rows = some (.rejected (.scalar (.text x))) →
      Joined rows (i+1) n rest → Joined rows i (n+1) (x ++ rest)

theorem errors_iff (rows : Rows) (i n : Nat) (text : Text) :
    errors rows i n = some text ↔ Joined rows i n text := by
  constructor
  · induction n generalizing i text with
    | zero => intro h; cases h; exact .nil _
    | succ n ih =>
      intro h
      rw [errors] at h
      obtain ⟨r,found,h⟩ := Async.bind_some h
      cases r with
      | fulfilled => cases h
      | rejected v =>
        cases v with
        | scalar d =>
          cases d with
          | text =>
            obtain ⟨_,tail,h⟩ := Async.bind_some h
            cases h
            exact .cons found (ih _ _ tail)
          | _ => cases h
        | _ => cases h
  · intro h
    induction h with
    | nil => rfl
    | @cons i n x rest found _ ih =>
      rw [errors,found]
      change (errors rows (i+1) n >>= _) = _
      rw [ih]
      rfl

theorem joined_order {xs ys : Rows} {i n : Nat} {text : Text}
    (same : ∀ k, PromiseMethod.lookup k xs = PromiseMethod.lookup k ys) (ok : Joined xs i n text) :
    Joined ys i n text := by
  induction ok with
  | nil => exact .nil _
  | cons cell _ ih => exact .cons ((same _).symm.trans cell) ih

end JsProof.Test262.AsyncPromiseMixed

import ObjectDateNumber

/-!
The prefix may run arbitrary user code. Only the position of the first
failed argument matters. The suffix is unrestricted, including extra
arguments beyond the setter's arity. All effects up to the throw survive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

variable {S : Type} {w t u : World S} {f : Coerce S} {xs : List Value}
  {ns : List Epoch} {v err : Value}

theorem Converts.thenThrow (before : Converts f xs w (.normal ns) t)
    (failed : f v t = some (.throwValue err,u)) (ys : List Value) :
    Converts f (xs ++ v::ys) w (.throwValue err) u := by
  generalize h : Completion.normal ns = c at before
  induction before generalizing ns with
  | done => exact .abrupt failed
  | abrupt _ | error _ => cases h
  | @more _ _ _ _ _ c _ call _ ih =>
    cases c with
    | normal a => exact .more call (ih failed (ns := a) rfl)
    | _ => contradiction

private theorem positioned (xs : List Value) (v : Value) (ys : List Value) (n : Nat)
    (pos : xs.length < n) :
    ∃ zs, (xs ++ v::ys).take n = xs ++ v::zs := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => cases pos
    | succ k => exact ⟨ys.take k,rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => cases pos
    | succ k =>
      obtain ⟨zs,h⟩ := ih k (Nat.lt_of_succ_lt_succ pos)
      exact ⟨zs,congrArg (x::·) h⟩

theorem stops_at_throw {m : Method} {i : ObjectId} {e : Epoch}
    (present : w.internal i = some e)
    (before : Converts f xs w (.normal ns) t)
    (failed : f v t = some (.throwValue err,u))
    (position : xs.length < m.arity) (ys : List Value) :
    Update m f w i (xs ++ v::ys) (.throwValue err) u := by
  apply Update.abrupt present (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) position))
  have nonempty : (xs ++ v::ys).isEmpty = false := by cases xs <;> rfl
  obtain ⟨zs,h⟩ := positioned xs v ys m.arity position
  rw [supplied,nonempty,ite_eq_right (by decide : ¬false = true),h]
  exact before.thenThrow failed zs

end JsProof.Objects.Dates

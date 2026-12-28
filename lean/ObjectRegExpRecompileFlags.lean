import ObjectRegExpRecompileOrder
import ObjectRegExpStrictGrammar

/-! Positive evidence for abrupt initialization is independent of
the selected partial matcher implementation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRecompile
open Values (Text)
variable {α : Type} {parser : Text → Text → Option α}

def checked (parser : Text → Text → Option α) (s f : Text) : Option (Decision α) :=
  if (RegExpFault.diagnose s f).isSome then some .invalid
  else if RegExpStrict.invalid s f then some .invalid
  else (parser s f).map Decision.valid

theorem violation (bad : checked parser s f = some .invalid) :
    RegExpFault.Rejects s f ∨ RegExpStrict.Rejected s f := by
  unfold checked at bad
  split at bad
  next found =>
    cases check : RegExpFault.diagnose s f with
    | none => rw [check] at found;cases found
    | some => exact .inl (RegExpFault.rejected check)
  next =>
    split at bad
    next strict => exact .inr (RegExpStrict.rejected strict)
    next =>
      cases seen : parser s f <;> rw [seen] at bad <;> cases bad

theorem validated (ok : checked parser s f = some (.valid p)) : parser s f = some p := by
  unfold checked at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases seen : parser s f with
  | none => rw [seen] at ok;cases ok
  | some => rw [seen] at ok;cases ok;rfl

theorem no_commit {S : Type} {r : Runtime α S} {m t : Memory α S}
    (h : r.classify = checked parser)
    (bad : Finished r m i s f (.syntaxError,t)) :
    m = t ∧ (RegExpFault.Rejects s f ∨ RegExpStrict.Rejected s f) := by
  cases bad with
  | invalid denied => rw [h] at denied;exact ⟨rfl,violation denied⟩
  | valid _ did =>
    obtain ⟨c,_,_,eq⟩ := did
    cases c with
    | normal b => cases b <;> cases eq
    | _ => cases eq

end JsProof.Objects.RegExpRecompile

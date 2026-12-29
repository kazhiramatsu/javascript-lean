import Test262BufferSpeciesRun

/-!
A ready result in this profile cannot alias the source bytes. Derive a general
byte frame property and its zero-initialized specialization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSpecies
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice


theorem same_id {h : Store} {c b t shared len n body}
    (made : construct shared len n body h c = some (b,t)) :
    b.id = b.data := by
  unfold construct at made
  split at made
  · cases made;rfl
  · cases body <;> cases made <;> rfl
  · cases made

theorem fresh {shared len w n} {b : Block} (distinct : b.id = b.data)
    (done : post shared w (source shared len) b = .ready n) :
    0 ≠ b.data := by
  intro eq
  obtain ⟨id,data,slots⟩ := b
  change id = data at distinct
  subst id
  change 0 = data at eq
  subst data
  cases slots with
  | none => cases done
  | some k =>
    cases shared <;> cases k <;> cases done

theorem copied_invocation {s len w body h c b n t}
    (call : Invoked s len w body h (.constructed c b (.ready n),t))
    (bytes : DataViews.Bytes) :
    Copied 0 b.data w.first n bytes (copy 0 b.data w.first n bytes) := by
  cases call with
  | built _ made valid =>
    exact copied (fresh (same_id made) valid) _ _ _

theorem bytes_zero {s len w body h c b n t}
    (call : Invoked s len w body h (.constructed c b (.ready n),t))
    (id i : Nat) :
    copy 0 b.data w.first n (fun _ _ => 0) id i = 0 := by
  have effects := copied_invocation call (fun _ _ => 0)
  by_cases test : id = b.data
  · subst id
    by_cases ok : i < n
    · exact effects.exact i ok
    · exact effects.unchanged _ i (.inr (Nat.le_of_not_lt ok))
  · exact effects.unchanged _ i (.inl test)

end JsProof.Test262.BufferSpecies

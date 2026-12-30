import ObjectIntlDatePlainFields
import ObjectStringSearch

/-!
The absence of a time zone field alone does not imply substring absence. A disjoint leading code unit suffices. Preserve the result of the actual UTF-16 indexOf model, including the empty-query exception to such a rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DatePlain
open Values (Text Number)


def distinguished (u : Nat) : Prop := u = 67 ∨ u = 71 ∨ u = 85
def excludes (s : Text) : Prop := ∀ c, c ∈ s → ¬distinguished c

theorem tail_excludes {xs ys : Text} (x : excludes xs) (y : excludes ys) :
    excludes (xs ++ ys) := by
  induction xs with
  | nil => exact y
  | cons h t ih =>
    intro c member
    cases member with
    | head => exact x _ (.head _)
    | tail _ hit => exact ih (fun u occ => x u (.tail _ occ)) c hit

theorem unrelated {xs : Text} (h : excludes xs) {c : Nat} (top : distinguished c)
    (tail : Text) (i : Nat) : ¬Strings.Occurrence.At xs (c::tail) i := by
  intro occ
  have key := occ.2
  have missed : excludes (xs.drop i) := by
    clear key occ
    induction i generalizing xs with
    | zero => exact h
    | succ i ih =>
      cases xs with
      | nil => exact fun k occ => nomatch occ
      | cons a xs => exact ih (fun k hit => h k (.tail _ hit))
  cases r : xs.drop i with
  | nil => rw [r] at key; cases key
  | cons d ds =>
    rw [r] at key missed
    change d::ds.take tail.length = c::tail at key
    have eq := (List.cons.inj key).1
    rw [eq] at missed
    exact missed _ (.head _) top

theorem not_found {s : Text} (h : excludes s) {c : Nat} (p : distinguished c)
    (tail : Text) (n : Number) :
    Strings.Search.answer s (c::tail) n .indexOf = .number (Number.ofInt (-1)) := by
  unfold Strings.Search.answer
  cases seen : Strings.Occurrence.first s (c::tail) (Strings.Search.clamp s n) with
  | none => rfl
  | some i =>
    exact False.elim (unrelated h p tail i ((Strings.Search.matches_first n).mp seen).2.1)

end JsProof.Objects.Intl.DatePlain

import ObjectStringSplit

/-!
Direct projection of getLocaleBaseName in the authenticated testIntl.js helper. The delimiter test counts UTF-16 code units.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessFacts
open Objects.Strings.Splitting (limit split Split selected)
open Values (Text)

namespace Locale
/-- The first component is a language. Only later single-code-unit
components introduce extensions or private use. No canonicalization. -/
def scan (kept : Text) : List Text → Option Text
  | [] => none
  | x::xs => if x.length = 1 then some kept else scan (kept ++ 45 :: x) xs

inductive Prefix : Text → List Text → Option Text → Prop where
  | done : Prefix kept [] none
  | stop (one : (x : Text).length = 1) : Prefix kept (x::xs) (some kept)
  | next (long : (x : Text).length ≠ 1) (rest : Prefix (kept ++ 45 :: x) xs out) :
      Prefix kept (x::xs) out

theorem prefix_iff (kept : Text) (xs : List Text) (out : Option Text) :
    scan kept xs = out ↔ Prefix kept xs out := by
  constructor
  · intro ok;subst out
    induction xs generalizing kept with
    | nil => exact .done
    | cons x xs ih =>
      by_cases one : x.length = 1
      · rw [scan,ite_eq_left one]; exact .stop one
      · rw [scan,ite_eq_right one]; exact .next one (ih _)
  · intro ok
    induction ok with
    | done => rfl
    | stop one => rw [scan,ite_eq_left one]
    | next long _ rest => rw [scan,ite_eq_right long,rest]

def base (s : Text) :=
  match split s (some [45]) (limit none) with
  | [] => s
  | lang::xs => (scan lang xs).getD s

inductive Returns (s : Text) : Text → Prop where
  | empty (input : Split s (some [45]) (limit none) []) : Returns s s
  | found (input : Split s (some [45]) (limit none) (lang::xs))
      (kept : Prefix lang xs out) : Returns s (out.getD s)

theorem base_iff : base s = out ↔ Returns s out := by
  constructor
  · intro eq;subst out
    have parts := selected s (some [45]) (limit none)
    unfold base
    cases got : split s (some [45]) (limit none) with
    | nil => rw [got] at parts;exact .empty parts
    | cons lang xs =>
      rw [got] at parts
      exact .found parts ((prefix_iff ..).mp rfl)
  · intro ok
    cases ok with
    | empty parts =>
      rw [base,Objects.Strings.Splitting.split_iff.mpr parts]
    | found parts cut =>
      rw [base,Objects.Strings.Splitting.split_iff.mpr parts]
      exact congrArg (fun x => x.getD s) ((prefix_iff ..).mpr cut)
end Locale

end JsProof.Test262.HarnessFacts

import ObjectRegExpViolation
import ObjectRegExpCursor

/-! ECMA-262 (2025) §§22.2.2.1–3 and 22.2.3.3. Flags on the empty
alternative change no matching operations. Flag validity is checked
on the entire input. Any repetition of the same code unit suffices
for rejection, regardless of the intervening characters. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSpelling
open Values (Text)
open Test262.Negative.RegExp (Claim Permitted flagsOK Unique unique_iff)
open RegExpFault (ascii exact_input)

def same (x y : Char) := decide (x = y)

theorem permits (cs : List Char) (strict : Bool) :
    flagsOK cs = true ↔ Permitted strict (.flags cs) := by
  constructor
  · intro ok
    obtain ⟨a,compatible⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨all,one⟩ := Bool.and_eq_true_iff.mp a
    exact .flags all (unique_iff.mp one) (Bool.not_eq_true' _ |>.mp compatible)
  · exact Permitted.checked

theorem occurs (c : Char) (ys zs : List Char) :
    (ys ++ (c :: zs)).any (same c) = true := by
  induction ys with
  | nil =>
    rw [List.nil_append,List.any_cons]
    change (decide (c = c) || _) = true
    rw [decide_eq_true rfl]
    rfl
  | cons x xs ih =>
    rw [List.cons_append,List.any_cons,ih,Bool.or_true]

theorem repeated (c : Char) (xs ys zs : List Char) :
    ¬ Unique same (xs ++ (c :: (ys ++ (c :: zs)))) := by
  induction xs with
  | nil =>
    intro yes
    cases yes with
    | cons no _ => exact Bool.noConfusion (no.symm.trans (occurs c ys zs))
  | cons _ _ ih =>
    intro yes
    cases yes with
    | cons _ more => exact ih more

theorem duplicate (c : Char) (xs ys zs : List Char) :
    flagsOK (xs ++ (c :: (ys ++ (c :: zs)))) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact repeated c xs ys zs
    (unique_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2)

def legal (f : Text) : Bool :=
  match ascii f with
  | some cs => flagsOK cs
  | none => false

def invalid (_pattern f : Text) : Bool :=
  match ascii f with
  | some cs => !flagsOK cs
  | none => false

def Compiles (f : Text) :=
  (∃ cs : List Char, cs.map Char.toNat = f ∧ ∀ strict, Permitted strict (.flags cs)) ∧
    RegExpCore.Forward RegExpCore.epsilon ∧
    ∀ x k, RegExpCore.epsilon x k = k x

theorem compiled (ok : legal f = true) : Compiles f := by
  unfold legal at ok
  split at ok
  next cs eq =>
    exact ⟨⟨cs,(exact_input eq).1,fun strict => (permits cs strict).mp ok⟩,
      RegExpCore.empty_forward,fun _ _ => rfl⟩
  next => cases ok

theorem rejected (bad : invalid [] f = true) : RegExpFault.Rejects [] f := by
  unfold invalid at bad
  split at bad
  next cs eq =>
    have no : flagsOK cs = false := Bool.not_eq_true' _ |>.mp bad
    have reason : RegExpFault.Violation [] cs (.flags cs) := .flags no
    exact ⟨[],cs,_,rfl,(exact_input eq).1,reason,reason.impossible⟩
  next => cases bad

end JsProof.Objects.RegExpSpelling

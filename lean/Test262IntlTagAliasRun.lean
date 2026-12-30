import Test262IntlTagAliasRows

/-!
Full source execution for helper calls, GetCanonicalLocales with expected
subtags or RangeError, and every tested loop iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagAlias
open Values Objects


open Intl.TagAlias (positive alias matched replaced helper Matched Replaced malformed
  Failed failed Helper rules checked)
open Intl.Options (ascii)

def short (key : Text) := ascii "und-u-" ++ key
def long (key : Text) := short key ++ ascii "-yes"
def removes (key : Text) := alias (long key) (short key)
def keeps (key : Text) := positive (long key) (long key)

inductive ForEach (p : Text → Prop) : List Text → Prop where
  | done : ForEach p []
  | next : p x → ForEach p xs → ForEach p (x::xs)

theorem loop {f : Text → Bool} {p : Text → Prop} {xs : List Text}
    (step : ∀ x, f x = true → p x) (ok : xs.all f = true) : ForEach p xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (step x ok.1) (ih ok.2)

def check : Program → Bool
  | .table k rows => table k rows
  | .yes a b => decide (a.length = 5 ∧ b.length = 5) && a.all removes && b.all keeps
  | .digits bad good =>
    decide (bad.length = 2 ∧ good.length = 1) &&
    bad.all malformed && good.all (fun s => positive s s)

def verify (profile : Profile) (p : Program) :=
  decide (p.profile = profile) && check p

def Done : Program → Prop
  | .table k rows => Table k rows
  | .yes a b =>
    (a.length = 5 ∧ b.length = 5) ∧ ForEach (fun k => Replaced (long k) (short k)) a ∧
      ForEach (fun k => Matched (long k) (long k)) b
  | .digits bad good =>
    (bad.length = 2 ∧ good.length = 1) ∧
      ForEach (fun s => Helper s false ∧ Failed (rules .cldr48) s) bad ∧
      ForEach (fun s => Matched s s) good

def Passed (profile : Profile) (p : Program) : Prop := p.profile = profile ∧ Done p

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  have value := ok.2
  cases p with
  | table k rows => exact visited value
  | yes a b =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at value
    exact ⟨value.1.1,loop (fun _ valid => replaced valid) value.1.2,
      loop (fun _ valid => matched valid) value.2⟩
  | digits bad good =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at value
    refine ⟨value.1.1,loop ?_ value.1.2,loop (fun _ valid => matched valid) value.2⟩
    intro s violation
    exact ⟨checked (by rw [helper,violation];rfl), failed _ violation⟩

end JsProof.Test262.IntlTagAlias

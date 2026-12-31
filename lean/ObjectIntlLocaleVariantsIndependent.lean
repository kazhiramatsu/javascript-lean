import ObjectIntlLocaleVariantsCall

/-!
Neither optional capability changes the result when both overrides
are absent. Old keyword values remain in the rendered locale string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleVariants
open Preference (Features)
open Options.Record (Bag)
open LocaleGetterOrder (Slot)
open Values (Text)

def free (b : Bag) :=
  (Key.setting b .casing).isNone && (Key.setting b .numeric).isNone

def full : Features := ⟨true,true⟩

theorem unchanged {b} (ok : free b = true) (f : Features) (ks) (k) :
    updatedKey f b ks k = updatedKey full b ks k := by
  rw [free,Bool.and_eq_true] at ok
  have one : Key.setting b .casing = none := by
    cases eq : Key.setting b .casing with
    | none => rfl
    | some _ => rw [eq] at ok; cases ok.1
  have two : Key.setting b .numeric = none := by
    cases eq : Key.setting b .numeric with
    | none => rfl
    | some _ => rw [eq] at ok; cases ok.2
  cases k with
  | casing =>
    unfold updatedKey; rw [one]
    cases f with | mk x y => cases x <;> rfl
  | numeric =>
    unfold updatedKey; rw [two]
    cases f with | mk x y => cases y <;> rfl
  | _ => rfl

theorem uniform {b} (ok : free b = true) (f : Features) (e ks) :
    make f b e ks = make full b e ks := by
  unfold make
  dsimp only
  rw [unchanged ok f ks .casing,unchanged ok f ks .numeric]
  rfl

theorem independent {xs} (ok : free (bag xs) = true) (f : Features) (s) :
    build f s xs = build full s xs := by
  unfold build
  dsimp only
  have same : ∀ e ks, make f (bag xs) e ks = make full (bag xs) e ks := uniform ok f
  cases updateId (primary (LanguageId.parse s)) (bag xs) with
  | none => rfl
  | some base =>
    cases extension (keywordTail (LanguageId.parse s)) with
    | none => rfl
    | some ks =>
      dsimp only
      rw [same base ks]

end JsProof.Objects.Intl.LocaleVariants

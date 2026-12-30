import ObjectIntlNumberUnitCompletion
import ObjectIntlCatalogProbe
import ObjectStringCase
import ObjectIntlLanguageIdAlias
import ObjectArrayDenseTrace

/-!
Currency spelling and style. String.prototype.toUpperCase uses the full Unicode algorithm while IsWellFormedCurrencyCode uses only ASCII. Their results are compared only after the latter has succeeded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberUnit
open Values (Text)
open Options (ascii)
open Locales (text)
open Catalogue (Loop loop)
open Strings.Casing (transform Transformed transform_iff)

def currencyEntry (raw : Text) : Input := ⟨.money,some raw,none⟩
def unitEntry (raw : Text) : Input := ⟨.measure,none,some raw⟩

def checkCode (positive : Bool) (raw : Text) :=
  if positive then matchesVerdict (currencyEntry raw) .ready &&
    decide (transform .upper raw = upper raw)
  else matchesVerdict (currencyEntry raw) .malformedCurrency

def Code (positive : Bool) (raw : Text) : Prop :=
  if positive then Executed (currencyEntry raw) .ready ∧
    Transformed .upper raw (upper raw) ∧
    ResultField.Fresh "currency" (some (text (upper raw)))
  else Executed (currencyEntry raw) .malformedCurrency

theorem code {positive raw} (ok : checkCode positive raw = true) : Code positive raw := by
  unfold checkCode at ok
  unfold Code
  cases positive with
  | false => exact executes ok
  | true =>
    have pass := (Bool.and_eq_true _ _).mp ok
    have run := executes pass.1
    exact ⟨run,transform_iff.mp (of_decide_eq_true pass.2),(run.input.observe rfl).currency⟩

def german := LanguageId.parse (ascii "de-de")
theorem normalized : LanguageId.Normal german german ∧ german.render = ascii "de-DE" :=
  ⟨LanguageId.normalized rfl,rfl⟩

def Each (xs : List Text) :=
  ∀ (h : Store) p fn call (judge : Value → Bool), (xs.map text).all judge = true →
  let index := h.nodes.length
  let world := (Canonical.normal p h xs).2
  ArrayCallback.Executes (ArrayCallback.Dense.ops call fn judge) world
    (ArrayCallback.Dense.request index fn)
    ⟨.normal .undef,world,ArrayCallback.Dense.events index fn 0 (xs.map text)⟩

structure Traversed (P : Text → Prop) (xs : List Text) : Prop where
  visited : Loop P xs
  dense : ∀ (p : ObjectId) (h : Store), Canonical.Created p h xs
  each : Each xs

theorem traversal {P : Text → Prop} {xs} (small : xs.length ≤ 120)
    (all : ∀ x ∈ xs, P x) : Traversed P xs := by
  have fits := Nat.le_trans small (show 120 ≤ Arrays.maxLength from by decide)
  refine ⟨loop all,fun p h => Canonical.created _ _ fits,?_⟩
  intro h p fn call judge good
  exact ArrayCallback.Dense.executes call fn (Canonical.created p h fits).node
    (by rw [List.length_map];exact fits) good

def checkTable (f : Text → Bool) (xs : List Text) :=
  !xs.isEmpty && decide (xs.length ≤ 120) && xs.all f

theorem checkedTable {xs f} {P : Text → Prop} (ok : checkTable f xs = true)
    (step : ∀ s, f s = true → P s) : xs.isEmpty = false ∧ Traversed P xs := by
  rw [checkTable,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,Values.checked_all] at ok
  exact ⟨ok.1.1,traversal ok.1.2 (fun x mem => step x (ok.2 x mem))⟩

end JsProof.Objects.Intl.NumberUnit

import ObjectIntlCollatorDataRun
import Test262IntlSupportedShapeCases
import Test262Reflexivity
import ObjectIntlResultField

/-!
Drive the lookup filter for the available languages. Phonebook mode is
conditional on one of the two exact resolved locales. The indexOf guard
is an actual dense-array search with the two possible successful exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorData
open Values Objects


open Intl
open Intl.CollatorData
open Intl.Options (ascii)
open Intl.Canonical (Tags)
open ArrayCallback.Dense (buffer base)
set_option exponentiation.threshold 4096

def basic : Tags := [ascii "de",ascii "en",ascii "es",ascii "fr",ascii "it"]
def sensitivity : Tags := [ascii "de",ascii "en",ascii "es",ascii "it"]

def Supported (xs : Tags) : Prop :=
  ∀ f m, SupportedAll.Data f m .lookup xs →
    ∀ h, SupportedAll.Answer h f m .lookup xs

theorem supported {xs} (ok : IntlSupportedShape.legal xs = true) : Supported xs :=
  fun _ _ data h => SupportedAll.answer h (IntlSupportedShape.request ok) data

theorem basicSupported : Supported basic := supported (by kernel_rfl)
theorem sensitivitySupported : Supported sensitivity := supported (by kernel_rfl)

def first := ascii "de-DE-u-co-phonebk"
def second := ascii "de-u-co-phonebk"
def lookupStore : Heap Unit := ⟨[buffer none (values [first,second])],()⟩

def fail : Calls Unit := fun _ _ _ h => (.typeError,h)

def Found (x : Text) (i : Nat) :=
  ArraySearch.invoke (base fail) lookupStore ⟨.indexOf,.object 0,Compare.text x,none⟩ 2 =
    some (.normal (ArrayCallback.indexValue i),lookupStore) ∧
  (ArrayCallback.indexValue i) ≠ .primitive (.number (Values.Number.ofInt (-1)))

theorem foundFirst : Found first 0 := by
  exact ⟨by kernel_rfl,by decide⟩

theorem foundSecond : Found second 1 := by
  exact ⟨by kernel_rfl,by decide⟩

def Chosen (t : Text) := t = first ∨ t = second

theorem active {t} (selected : Chosen t) :
    (Found t 0 ∨ Found t 1) ∧ ResultField.Fresh "locale" (some (Compare.text t)) := by
  refine ⟨?_,ResultField.fresh ..⟩
  rcases selected with rfl|rfl
  · exact .inl foundFirst
  · exact .inr foundSecond

end JsProof.Test262.IntlCollatorData

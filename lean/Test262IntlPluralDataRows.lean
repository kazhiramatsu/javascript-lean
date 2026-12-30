import Test262IntlPluralDataRead
import Test262IntlRangeErrorsSetup
import ObjectIntlResultField
import ObjectEnumerateArray

/-!
The available category set, never its order, is locale data. Start from a primitive locale argument and project the fresh array and its result property from resolvedOptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralData
open Values Objects


open Intl Intl.PluralData
open IntlRangeErrors (Setup)
open IntlConstruction (ctor proto calls)
open Options (ascii)

def request (l : Locale) := Locales.text (ascii l.tag)
def normalized (l : Locale) :=
  (Setup.us.made.2.allocate (ArrayCallback.Dense.buffer (some 0) [request l])).2

/-- Singleton string fast path on the fixed set of non-alias language IDs. No user
    conversion, locale objects or duplicate elimination are involved. -/
def supported (tag : Text) :=
  Strings.allowed tag && Language.language tag && !Language.rejected tag &&
    locales.any (fun l => decide (tag = ascii l.tag))

def start (l : Locale) (next : Resolve.Continue Unit A) (i : ObjectId) (h : Heap Unit) :=
  if supported (ascii l.tag) then
    Resolve.finish .plural i .undef next [Canonical.normalized (ascii l.tag)]
      (h.allocate (ArrayCallback.Dense.buffer (some 0) [request l])).2
  else none

def Entered (l : Locale) : Prop :=
  ∀ A (next : Resolve.Continue Unit A),
    Allocate.begin Service.plural ctor (some ctor) [request l] Setup.us.frame
      (Allocate.ordinary (IntlConstruction.ops Setup.us.frame)) (IntlConstruction.ops Setup.us.frame)
      (fun _ => proto)
      (fun i _ => start l next i) =
    next Setup.us.receiver [ascii l.tag] .undef (normalized l)

theorem entered (l : Locale) : Entered l := by
  have good : supported (ascii l.tag) = true := by cases l <;> kernel_rfl
  have tag : Canonical.normalized (ascii l.tag) = ascii l.tag := by cases l <;> kernel_rfl
  intro A next
  rw [Allocate.begin,invoked,Allocate.ordinary_agrees,Setup.us.allocated]
  change start l next Setup.us.receiver Setup.us.made.2 = _
  rw [start,good,ite_eq_left rfl,tag]
  rfl

def names (p : MathRange.Category → Bool) : List Text :=
  (categories p).map (fun c => ascii c.name)

def Row.verify (r : Row) := decide (names (covered r.locale) = r.expected)

structure Compared (r : Row) : Prop where
  dispatch : IntlConstruction.Selected Service.plural Setup.us.frame
  start : Entered r.locale
  initialized : Setup.us.slots Setup.us.receiver Service.plural.name = true
  possible : ∀ x, covered r.locale (cardinal r.locale x) = true
  allOnly : Matches r.locale (covered r.locale)
  sequence : ∀ p, Matches r.locale p → names p = r.expected
  result : ∀ (h : Heap Unit) (f : Arrays.Factory Unit),
    ∃ i t, Enumerate.Created f h (r.expected.map Locales.text) i t ∧
    ResultField.Fresh "pluralCategories" (some (.object i))

theorem compared {r : Row} (ok : r.verify = true) : Compared r := by
  rw [Row.verify,decide_eq_true_eq] at ok
  refine ⟨Setup.us.selected,entered _,Setup.us.prepared.brand,bounded _,available_iff _,?_,?_⟩
  · intro p matched
    rw [← ok,names,names,ordered matched]
  · intro h f
    have small : (r.expected.map Locales.text).length ≤ Arrays.maxLength := by
      rw [List.length_map,← ok]
      cases r.locale <;> decide
    obtain ⟨i,t,done⟩ := Enumerate.create_small f h small
    exact ⟨i,t,Enumerate.created done,ResultField.fresh _ _⟩

end JsProof.Test262.IntlPluralData

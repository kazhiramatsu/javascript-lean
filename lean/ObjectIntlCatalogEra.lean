import ObjectIntlCatalogSort
import ObjectTemporalCalendarId
import Test262Reflexivity

/-!
The Era/MonthCode proposal §1.1.1 requires the complete Table 1,
including two aliases. ECMA-402 (2026) §6.9.1 has the weaker ISO
requirement. Distinguish the available raw types from the canonical
identifiers returned after the §8.3.2 filter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Era
open Values (Text)
open Options (ascii)
open Temporal.CalendarId (Host known)

def table : List Text :=
  ["buddhist","chinese","coptic","dangi","ethioaa",
   "ethiopic","ethiopic-amete-alem","gregory","hebrew","indian",
   "islamic-civil","islamic-tbla","islamic-umalqura","islamicc","iso8601",
   "japanese","persian","roc"].map ascii

def canon (x : Text) :=
  if x = ascii "ethiopic-amete-alem" then ascii "ethioaa"
  else if x = ascii "islamicc" then ascii "islamic-civil"
  else x

def names (entries : List Text) := entries.filter fun x => decide (canon x = x)

def expected := names table

def extended := table.take 10 ++ [ascii "islamic",ascii "islamic-civil",
  ascii "islamic-rgsa"] ++ table.drop 11

def engine := names extended

def smaller (x y : Text) := ArraySort.lex x y && !decide (x = y)

def order : List Text → Bool
  | [] => true
  | x::xs => xs.all (smaller x) && order xs

theorem ordered {xs} (ok : order xs = true) : Sorted xs := by
  induction xs with
  | nil => exact .nil
  | cons x t ih =>
    rw [order,Bool.and_eq_true] at ok
    refine .cons ?_ (ih ok.2)
    intro y hit
    have lt := (Values.checked_all ..).mp ok.1 y hit
    rw [smaller,Bool.and_eq_true,Bool.not_eq_true'] at lt
    exact ⟨lt.1,of_decide_eq_false lt.2⟩

structure Available (xs : List Text) : Prop where
  ordered : Sorted xs
  iso : supported Temporal.ISO.isoId xs = true
  cldr : xs.all known = true
  aliases : ∀ x ∈ xs, canon x ∈ xs
  paired : ∀ x ∈ [ascii "islamicc",ascii "ethiopic-amete-alem"], canon x ∈ xs → x ∈ xs

def valid (xs : List Text) :=
  order xs && supported Temporal.ISO.isoId xs && xs.all known &&
    xs.all (fun x => supported (canon x) xs) &&
    [ascii "islamicc",ascii "ethiopic-amete-alem"].all (fun x => supported x xs)

theorem validated {xs} (ok : valid xs = true) : Available xs := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ordered ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,
    fun x hit => supported_iff.mp ((Values.checked_all ..).mp ok.1.2 x hit),
    fun x hit _ => supported_iff.mp ((Values.checked_all ..).mp ok.2 x hit)⟩

def Available.host {xs : List Text} (d : Available xs) : Host :=
  ⟨fun x => supported x xs,d.iso,fun x h => (Values.checked_all ..).mp d.cldr x (supported_iff.mp h)⟩

theorem draft : Available table := validated (by kernel_rfl)
theorem deployed : Available extended := validated (by kernel_rfl)
theorem outputOrder : Sorted expected := ordered (by kernel_rfl)
theorem engineOrder : Sorted engine := ordered (by kernel_rfl)

theorem lengths : table.length = 18 ∧ expected.length = 16 ∧
    extended.length = 20 ∧ engine.length = 18 := ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Objects.Intl.Catalogue.Era

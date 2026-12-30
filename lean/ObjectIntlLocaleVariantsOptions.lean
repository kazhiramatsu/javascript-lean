import ObjectIntlLocaleGetterOrder
import ObjectIntlLocaleOriginalOptions
import ObjectIntlLocaleOriginalVariants
import ObjectIntlPreferenceRecord

/-!
ECMA-402 §§15.1.1–2. An ordinary option record with string values
and explicit undefined. The numeric option takes ToBoolean on the
string itself. Constructor reads have their specified order independently
of the property creation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleVariants
open Values (Text)
open Options (ascii field)
open Options.Record (Bag read initial)
open LocaleGetterOrder (Slot order)
open Preference (str)

abbrev Input := List (Slot × Option Text)

def bag (xs : Input) : Bag :=
  (xs.map (fun x => (x.1.name,(x.2.map str).getD .undef))).reverse

def find (b : Bag) (k : LocaleOptions.Kind) : Option Text :=
  match read b k.name with
  | .primitive (.text s) => some s
  | _ => none

def valid (b : Bag) : Slot → Bool
  | .numeric => true
  | .field k => (find b k).all fun s => Strings.allowed s && k.admits s

def checked (b : Bag) := order.all (valid b)

def Fetched (b : Bag) (k : LocaleOptions.Kind) (s : Text) : Prop :=
  k.Valid s ∧
  (∀ call, Get call (initial b) 1 (field k.name) (.object 1) 2
    (.normal (str s),initial b)) ∧
  ∀ strings, Strings.Coerced strings (initial b) (str s)
    .string strings.codec.asText (.normal s,initial b)

theorem fetched {b : Bag} (ok : checked b = true) {k s}
    (requested : Slot.field k ∈ order) (present : find b k = some s) : Fetched b k s := by
  have yes : (find b k).all (fun t => Strings.allowed t && k.admits t) = true :=
    (Values.checked_all _ _).mp ok (.field k) requested
  rw [present] at yes
  change (Strings.allowed s && k.admits s) = true at yes
  rw [Bool.and_eq_true] at yes
  refine ⟨LocaleOptions.Kind.admits_iff.mp yes.2,fun call => ?_,fun ops => LocaleSlot.primitive ops _ yes.1⟩
  have got : read b k.name = str s := by
    unfold find at present
    split at present
    next t found => cases present; exact found
    next => contradiction
  rw [← got]
  exact Options.Record.fetched _ _ _

theorem distinct {b : Bag} (ok : checked b = true) {s}
    (present : find b .variants = some s) :
    (LocaleOptions.split s).Nodup := by
  have mem : Slot.field .variants ∈ order := .tail _ (.tail _ (.tail _ (.head _)))
  exact (LocaleOriginal.distinct (fetched ok mem present).1).1

structure Obtained (b : Bag) : Prop where
  ordinary : ∀ call, LocaleOriginal.Reads b call (Options.names .locale)
  options : ∀ {k s}, Slot.field k ∈ order → find b k = some s → Fetched b k s
  distinct : ∀ {s}, find b .variants = some s → (LocaleOptions.split s).Nodup

theorem obtained {b} (ok : checked b = true) : Obtained b :=
  ⟨fun call => LocaleOriginal.reads b call _,fun mem present => fetched ok mem present,
    distinct ok⟩

end JsProof.Objects.Intl.LocaleVariants

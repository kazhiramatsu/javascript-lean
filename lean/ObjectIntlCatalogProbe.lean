import ObjectIntlCatalogServices
import ObjectIntlCanonicalResult

/-!
Use the dense CreateArrayFromList result for the supported names.
The second pass may include names absent from the service data.
Its true and false branches are both consequences of lookup, with
no assumption that all helper names occur in the first loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Options.Record (string)
open Options (field)

inductive Loop (check : Text → Prop) : List Text → Prop where
  | done : Loop check []
  | next : check s → Loop check ss → Loop check (s::ss)

theorem loop {f : Text → Prop} {xs} (all : ∀ x ∈ xs, f x) : Loop f xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih => exact .next (all _ (.head _)) (ih (fun _ hit => all _ (.tail _ hit)))

def Reads (k : Kind) (x : Text) :=
  ∀ h : Heap Unit, ∀ call,
    let (i,t) := h.allocate (propertyValue k x)
    Get call t i (field k.name) (.object i) 1 (.normal (string x),t)

structure FirstPass (k : Kind) (xs : List Text) (d : backend xs k) : Prop where
  nonempty : xs ≠ []
  array : ∀ p h, Canonical.Created (S:=Unit) p h xs
  iterations : Loop (fun x => selected xs k d x = some x ∧ Reads k x) xs

theorem first {k xs} (book : Published k xs) (d : backend xs k) : FirstPass k xs d :=
  ⟨book.nonempty,fun p h => Canonical.created p h book.lengths,
    loop fun x hit => ⟨valid book d hit,read k x⟩⟩

def agrees (k : Kind) (xs : List Text) (d : backend xs k) (x : Text) :=
  ∃ v, selected xs k d x = some v ∧ Reads k v ∧
    (v = x → supported x xs = true) ∧ (v ≠ x → supported x xs = false)

theorem optionTest {xs} (d : OptionsData xs) {x} (ok : inType x = true) :
    (if inType x then some (picked d x) else none) = some (picked d x) ∧
      (picked d x = x → supported x xs = true) ∧
      (picked d x ≠ x → supported x xs = false) := by
  rw [ite_eq_left ok]
  refine ⟨rfl,fun yes => supported_iff.mpr ((picked_iff d x).mp yes),?_⟩
  intro other
  cases h : supported x xs with
  | true => exact False.elim (other ((picked_iff d x).mpr (supported_iff.mp h)))
  | false => rfl

def helperKey (k : Kind) (x : Text) : Prop :=
  match k with
  | .units => x ∈ simple
  | .numerals | .calendars => inType x = true
  | _ => False

theorem second {k xs} (book : Published k xs) (d : backend xs k) {ys}
    (admissible : ∀ y ∈ ys, helperKey k y) :
    Loop (agrees k xs d) ys := by
  apply loop
  intro y hit
  have ok := admissible y hit
  cases k with
  | numerals | calendars =>
    change OptionsData xs at d
    have yes := optionTest (x:=y) d ok
    exact ⟨picked d y,yes.1,read _ _,yes.2⟩
  | units =>
    have mem := book.sanctioned rfl y ok
    exact ⟨y,valid book d mem,read _ _,fun _ => supported_iff.mpr mem,
      fun ne => False.elim (ne rfl)⟩
  | zones | currencies | collations => exact False.elim ok

theorem digitKeys {xs} (book : Published .numerals xs) {keys}
    (table : ∀ x ∈ keys, x ∈ digits) : Loop (fun x => supported x xs = true) keys :=
  loop fun x hit => supported_iff.mpr (book.required rfl x (table x hit))

end JsProof.Objects.Intl.Catalogue

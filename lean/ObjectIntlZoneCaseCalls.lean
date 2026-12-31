import ObjectIntlZoneCaseOrder
import ObjectIntlDateOffsetReject
import ObjectIntlCanonicalResult

/-!
Each identifier yields three formatter instances. The two String
calls precede all three. The caller checks the original spelling first,
then the upper and lower forms. Inputs are the same named lookup path
after folding, not three independent zone data assumptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneCase
open Values (Text)
open Locales (text)
open Options (ascii)
open Catalogue (Zone Zones)
open NamedZone (Edition select fold uppercase)

open NamedZone (Listed simple converted valid Returned)

def suitable (s : Text) :=
  simple s && valid s && valid (uppercase s) && valid (fold s)

variable {xs : List Text}

structure Checked (cat : Zones xs) (s : Text) : Prop where
  toLower : Strings.Casing.Transformed .lower s (fold s)
  toUpper : Strings.Casing.Transformed .upper s (uppercase s)
  locale : Canonical.collectInput Canonical.Box.ops Filter.before (text (ascii "en")) =
    some (.normal [ascii "en"],DateOffset.after true)
  initial : Returned .identifier cat.records s s
  caps : Returned .identifier cat.records (uppercase s) s
  lower : Returned .identifier cat.records (fold s) s

theorem checked {cat : Zones xs} {s} (input : suitable s = true)
    (ok : Listed cat s) : Checked cat s := by
  obtain ⟨y,hit⟩ := ok
  rw [suitable,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at input
  exact ⟨converted input.1.1.1 .lower,converted input.1.1.1 .upper,DateOffset.collected true,
    NamedZone.returned hit rfl input.1.1.2 .identifier,
    NamedZone.returned hit (NamedZone.caps s) input.1.2 .identifier,
    NamedZone.returned hit (NamedZone.twice s) input.2 .identifier⟩

inductive Checks (cat : Zones xs) : List Text → Prop where
  | done : Checks cat []
  | next {s ss} : Checked cat s → Checks cat ss → Checks cat (s::ss)

theorem checks {cat : Zones xs} {ids : List Text} (yes : ∀ x ∈ ids, Checked cat x) :
    Checks cat ids := by
  induction ids with
  | nil => exact .done
  | cons s ss ih => exact .next (yes s (.head _)) (ih (fun x mem => yes _ (.tail _ mem)))

def merged (input extra : List Text) := store [] (input ++ extra)

structure Conditions (cat : Zones xs) (input : List Text) : Prop where
  known : ∀ i ∈ input, Listed cat i
  extra : ∀ i ∈ xs, suitable i = true
  fits : (input ++ xs).length ≤ Arrays.maxLength

theorem array_bound (seen items) :
    (store seen items).length ≤ seen.length + items.length := by
  induction items generalizing seen with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have n : (Canonical.add seen x).length ≤ seen.length + 1 := by
      unfold Canonical.add;split
      · exact Nat.le_succ _
      · rw [List.length_append];exact Nat.le_refl _
    refine Nat.le_trans (ih (Canonical.add seen x)) ?_
    rw [List.length_cons,← Nat.add_assoc, Nat.add_assoc, Nat.add_comm xs.length,← Nat.add_assoc]
    exact Nat.add_le_add_right n _

theorem merged_bound {input extra : List Text}
    (fits : (input ++ extra).length ≤ Arrays.maxLength) :
    (merged input extra).length ≤ Arrays.maxLength := by
  have size := array_bound [] (input ++ extra)
  rw [List.length_nil,Nat.zero_add] at size
  exact Nat.le_trans size fits

end JsProof.Objects.Intl.ZoneCase

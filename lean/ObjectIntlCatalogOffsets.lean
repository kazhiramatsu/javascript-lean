import ObjectIntlCatalogProbe

/-!
An IANA release with the 26 nonzero Etc/GMT fixed identifiers
as Zone names plus UTC. The publication projects primary records.
No host offset or clock is consulted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Table
open Values (Text)
open Options (ascii)

def zone (east : Bool) (i : Nat) :=
  ascii (if east then "Etc/GMT-" else "Etc/GMT+") ++ (Nat.toDigits 10 i).map Char.toNat

def block (east : Bool) : Nat → List Text
  | 0 => []
  | n+1 => block east n ++ [zone east (n+1)]

def required := block false 12 ++ block true 14 ++ [ascii "UTC"]

structure TimeZones (xs : List Text) extends Zones xs where
  utc : (⟨ascii "UTC",ascii "UTC"⟩ : Zone) ∈ records
  fixed : ∀ east i, 0 < i → i ≤ (if east then 14 else 12) →
    (⟨zone east i,zone east i⟩ : Zone) ∈ records
  primaryNames : ∀ z ∈ records, z.name = z.primary → z.name ∈ xs

def Visits (xs : List Text) := Loop (fun x => supported x xs = true)

theorem Visits.append {xs a b} (first : Visits xs a) (other : Visits xs b) :
    Visits xs (a ++ b) := by
  induction first with
  | done => exact other
  | next x _ ih => exact .next x ih

theorem offsets {xs} (d : TimeZones xs) (east : Bool) (n : Nat)
    (ok : n ≤ if east then 14 else 12) : Visits xs (block east n) := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    have available := d.fixed east (n+1) (Nat.zero_lt_succ _) ok
    have hit : zone east (n+1) ∈ xs := d.primaryNames _ available rfl
    exact Visits.append (ih (Nat.le_of_succ_le ok)) (.next (supported_iff.mpr hit) .done)

theorem fixed {xs} (d : TimeZones xs) : Visits xs required :=
  Visits.append (Visits.append (offsets d false 12 (Nat.le_refl _))
    (offsets d true 14 (Nat.le_refl _)))
    (.next (supported_iff.mpr (d.primaryNames _ d.utc rfl)) .done)

theorem unsupported {xs : List Text} (bad : zone false 1 ∉ xs) :
    supported (zone false 1) xs = false ∧ ¬ Visits xs required ∧ ¬ Nonempty (TimeZones xs) := by
  have absent : supported (zone false 1) xs = false := by
    cases h : supported (zone false 1) xs with
    | false => rfl
    | true => exact False.elim (bad (supported_iff.mp h))
  have fails : ¬ Visits xs required := by
    intro success
    change Loop _ (zone false 1 :: _) at success
    cases success with
    | next first _ => rw [absent] at first; cases first
  exact ⟨absent,fails,fun ⟨d⟩ => fails (fixed d)⟩

end JsProof.Objects.Intl.Catalogue.Table

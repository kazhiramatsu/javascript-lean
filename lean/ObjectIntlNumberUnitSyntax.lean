import ObjectIntlNumberUnitPer

/-!
Exact membership in the sanctioned single-unit list or its ordered pair product. Currencies use ASCII uppercasing on exactly three letters, independent of a currency registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberUnit
open Values (Text)
open Catalogue (simple supported supported_iff)

def wellFormed (x : Text) :=
  supported x simple ||
    match seek x with
    | some (a,b) => (seek (per ++ b)).isNone && supported a simple && supported b simple
    | none => false

inductive Legal : Text → Prop where
  | simpleUnit : x ∈ simple → Legal x
  | ratio : a ∈ simple → b ∈ simple → Legal (compound a b)

theorem wellFormed_iff {x} : wellFormed x = true ↔ Legal x := by
  rw [wellFormed,Bool.or_eq_true,supported_iff]
  constructor
  · rintro (yes | yes)
    · exact .simpleUnit yes
    · cases hit : seek x with
      | none => rw [hit] at yes;cases yes
      | some pair =>
        obtain ⟨a,b⟩ := pair
        rw [hit] at yes
        dsimp only at yes
        rw [Bool.and_eq_true,Bool.and_eq_true,supported_iff,supported_iff] at yes
        rw [(first hit).rebuild]
        exact .ratio yes.1.2 yes.2
  · intro good
    cases good with
    | simpleUnit yes => exact .inl yes
    | ratio left right =>
      obtain ⟨matched,unique⟩ := divided left right
      right
      rw [matched]
      dsimp only
      rw [unique,supported_iff.mpr left,supported_iff.mpr right]
      rfl

theorem rejected_iff {x} : wellFormed x = false ↔ ¬Legal x := by
  rw [← wellFormed_iff]
  exact Bool.eq_false_iff

theorem unique {a b c d : Text} (a0 : a ∈ simple) (b0 : b ∈ simple)
    (c0 : c ∈ simple) (d0 : d ∈ simple) (same : compound a b = compound c d) :
    a = c ∧ b = d := by
  have hit := (divided a0 b0).1
  rw [same,(divided c0 d0).1] at hit
  cases hit
  exact ⟨rfl,rfl⟩

theorem exclusive {a b : Text} (a0 : a ∈ simple) (b0 : b ∈ simple) : compound a b ∉ simple := by
  intro listed
  have hit := single listed
  rw [(divided a0 b0).1] at hit
  cases hit

def upper (s : Text) := s.map Canonical.upper
def currency (s : Text) := Catalogue.currency (upper s)
def Currency (s : Text) :=
  s.length = 3 ∧ ∀ c ∈ s, 65 ≤ Canonical.upper c ∧ Canonical.upper c ≤ 90

theorem currency_iff {s} : currency s = true ↔ Currency s := by
  rw [currency,Catalogue.currency,upper,List.length_map,List.all_map,Bool.and_eq_true,
    decide_eq_true_eq,Values.checked_all,Currency]
  exact ⟨fun ⟨len,all⟩ => ⟨len,fun c mem => of_decide_eq_true (all c mem)⟩,
    fun ⟨len,all⟩ => ⟨len,fun c mem => decide_eq_true (all c mem)⟩⟩

end JsProof.Objects.Intl.NumberUnit

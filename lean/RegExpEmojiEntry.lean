import RegExpEmojiTable

/-! A single consumed string. RGI_Emoji is the union of the six base
properties. The flag indicating an addition is checked at each terminal.
Emoji_Keycap_Sequence uses the existing class-set definition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.RegExp.Emoji

def cap : List Nat → Bool
  | [n,0xFE0F,0x20E3] => Sets.Operand.keycap.includes (.cap n)
  | _ => false

def matchesEntry (edition : Edition) (want : Category) (xs : List Nat) : Bool :=
  if want = .keycap then cap xs else
  match lookup table xs with
  | none => false
  | some (p,added) => decide ((added = false ∨ edition = .v17) ∧ (want = p ∨ want = .rgi))

def member (e : Edition) (p : Category) (xs : List Nat) : Bool :=
  decide (0 < xs.length ∧ xs.length ≤ 10) && matchesEntry e p xs

def InTable (e : Edition) (p : Category) (xs : List Nat) :=
  ∃ k added, Found table xs k added ∧ (added = false ∨ e = .v17) ∧ (p = k ∨ p = .rgi)

def Member (e : Edition) (p : Category) (xs : List Nat) : Prop :=
  (0 < xs.length ∧ xs.length ≤ 10) ∧
    (if p = .keycap then cap xs = true else InTable e p xs)

theorem membership {e : Edition} {p : Category} {xs : List Nat} :
    member e p xs = true ↔ Member e p xs := by
  unfold member Member matchesEntry
  rw [Bool.and_eq_true,decide_eq_true_eq]
  split
  next => exact Iff.rfl
  next ne =>
    constructor
    · rintro ⟨len,h⟩
      split at h
      next => cases h
      next k a hit => exact ⟨len,k,a,lookup_iff.mp hit,of_decide_eq_true h⟩
    · rintro ⟨len,k,a,hit,allowed⟩
      rw [lookup_iff.mpr hit]
      exact ⟨len,decide_eq_true allowed⟩

theorem keycap (e : Edition) (n : Nat) :
    Member e .keycap [n,0xFE0F,0x20E3] ↔ n = 0x23 ∨ n = 0x2A ∨ (0x30 ≤ n ∧ n ≤ 0x39) := by
  rw [← membership]
  exact Sets.keycap n

theorem monotone {p : Category} {xs : List Nat} (ok : Member .v16 p xs) :
    Member .v17 p xs := by
  unfold Member at *
  split at ok
  next yes => rw [ite_eq_left yes];exact ok
  next ne =>
    obtain ⟨len,k,a,found,_,eq⟩ := ok
    rw [ite_eq_right ne]
    exact ⟨len,k,a,found,.inr rfl,eq⟩

end JsProof.RegExp.Emoji

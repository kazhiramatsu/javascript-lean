import Test262UriReject

/-!
The four read intervals select exactly the non-hexadecimal UTF-16 units, including isolated surrogates. Only the first 103 unit classifications need finite reduction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHex
open JsProof.Values
open UriCodec (Mode escape Malformed)
open UriReject (Ready Reject Caught Repeated pad)

/-- Inclusive endpoints from the source's nested table. -/
def intervals : List (Nat × Nat) := [(0,47),(58,64),(71,96),(103,65535)]

def Selected (u : Nat) :=
  (0 ≤ u ∧ u ≤ 47) ∨ (58 ≤ u ∧ u ≤ 64) ∨ (71 ≤ u ∧ u ≤ 96) ∨ (103 ≤ u ∧ u ≤ 65535)

instance selectedDecision (u : Nat) : Decidable (Selected u) := by
  unfold Selected; infer_instance

def agrees (u : Nat) : Bool :=
  decide (Selected u ↔ NumericText.digit 16 u = none)

theorem ascii : NumericSpaces.checks agrees 0 103 = true := by kernel_rfl

theorem no_hex (lo : 103 ≤ u) : NumericText.digit 16 u = none := by
  have bad : ∀ a b : Nat, b ≤ 102 → ¬(a ≤ u ∧ u ≤ b) :=
    fun _ _ h k => Nat.not_le_of_lt lo (Nat.le_trans k.2 h)
  rw [NumericText.digit,ite_eq_right (bad 48 57 (by decide)),ite_eq_right (bad 65 70 (by decide)),
    ite_eq_right (bad 97 102 (by decide))]
  rfl

theorem selected_iff : Selected u ↔ u < 65536 ∧ NumericText.digit 16 u = none := by
  cases Nat.lt_or_ge u 103 with
  | inl small =>
    have eq := of_decide_eq_true ((NumericSpaces.checks_iff _ _ _).mp ascii u (Nat.zero_le _) small)
    exact ⟨fun yes => ⟨Nat.lt_trans small (by decide),eq.mp yes⟩,fun h => eq.mpr h.2⟩
  | inr large =>
    constructor
    · intro h
      refine ⟨?_,no_hex large⟩
      rcases h with ⟨_,b⟩|⟨_,b⟩|⟨_,b⟩|⟨_,b⟩
      · exact Nat.lt_of_le_of_lt b (by decide)
      · exact Nat.lt_of_le_of_lt b (by decide)
      · exact Nat.lt_of_le_of_lt b (by decide)
      · exact Nat.lt_succ_of_le b
    · intro h
      exact .inr (.inr (.inr ⟨large,Nat.le_of_lt_succ h.1⟩))

def width (r : Nat × Nat) := r.2-r.1+1

def total : List (Nat × Nat) → Nat
  | [] => 0
  | r::rs => width r + total rs

theorem positions : total intervals = 65514 := rfl

theorem members (r : Nat × Nat) (hit : r ∈ intervals) :
    r.1 ≤ r.2 ∧ r.2 < 65536 ∧ ∀ u, r.1 ≤ u → u ≤ r.2 → Selected u := by
  rcases List.mem_cons.mp hit with eq|tail
  · cases eq; exact ⟨by decide,by decide,fun _ l h => .inl ⟨l,h⟩⟩
  rcases List.mem_cons.mp tail with eq|rest
  · cases eq; exact ⟨by decide,by decide,fun _ l h => .inr (.inl ⟨l,h⟩)⟩
  rcases List.mem_cons.mp rest with eq|last
  · cases eq; exact ⟨by decide,by decide,fun _ l h => .inr (.inr (.inl ⟨l,h⟩))⟩
  rcases List.mem_cons.mp last with eq|endList
  · cases eq; exact ⟨by decide,by decide,fun _ l h => .inr (.inr (.inr ⟨l,h⟩))⟩
  cases endList

theorem coverage (small : u < 65536) (bad : NumericText.digit 16 u = none) :
    ∃ r ∈ intervals, r.1 ≤ u ∧ u ≤ r.2 := by
  rcases selected_iff.mpr ⟨small,bad⟩ with h|h|h|h
  · exact ⟨_,.head _,h⟩
  · exact ⟨_,.tail _ (.head _),h⟩
  · exact ⟨_,.tail _ (.tail _ (.head _)),h⟩
  · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),h⟩

end JsProof.Test262.UriHex

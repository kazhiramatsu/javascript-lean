import RegExpEmojiMatch

/-! Every positive item is independently a property member. This gives
a segmentation of the concatenated UTF-16 input, without backtracking
over the large concatenation during proof replay. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.RegExp.Emoji
open Property (text)

abbrev Strings := List (List Nat)

structure Input (xs : List Nat) : Prop where
  representable : Values.Text.Representable (text xs)
  decoded : Sets.Decodes (text xs) xs

theorem input (values : xs.all Sets.scalar = true) (limit : xs.length ≤ 0x110000) :
    Input xs :=
  ⟨(Sets.packed (n := 0) rfl values).capacity limit,Sets.decoding values⟩

def words (e : Edition) (p : Category) (ss : Strings) :=
  ss.all fun xs => xs.all Sets.scalar && member e p xs

structure Accepted (e : Edition) (p : Category) (ss : Strings) : Prop where
  scalar : ss.flatten.all Sets.scalar = true
  width : ss.flatten.length ≤ 10 * ss.length
  trace : Run e p ss.flatten
  live : ss ≠ [] → ss.flatten ≠ []
  item : ∀ w ∈ ss, Input w ∧ Member e p w ∧ test e p w = true

theorem accepted (ok : words e p ss = true) : Accepted e p ss := by
  induction ss with
  | nil =>
    exact ⟨rfl,Nat.le_refl _,.done,fun no => False.elim (no rfl),by
      intro w mem;cases mem⟩
  | cons w ws ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨scalar,hit⟩ := Bool.and_eq_true_iff.mp one
    have word := membership.mp hit
    have ran := ih more
    refine ⟨?_,?_,.next word ran.trace,?_,?_⟩
    · rw [List.flatten_cons,List.all_append,scalar,ran.scalar]
      rfl
    · rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add ran.width word.1.2
    · intro _ impossible
      have width := congrArg List.length impossible
      rw [List.flatten_cons,List.length_append,List.length_nil] at width
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq width))
        word.1.1
    · intro part mem
      cases mem with
      | head => exact ⟨input scalar (Nat.le_trans word.1.2 (by decide)),word,
          test_iff.mpr (singleton word)⟩
      | tail _ prior => exact ran.item _ prior

def close (ss : Strings) := text ss.flatten = (ss.map text).flatten

theorem joined (ok : words e p ss = true) (ne : ss ≠ []) (limit : ss.length ≤ 4096) :
    close ss ∧ Input ss.flatten ∧ test e p ss.flatten = true := by
  have checked := accepted ok
  have size := Nat.le_trans checked.width (Nat.mul_le_mul_left 10 limit)
  exact ⟨Sets.joined _,input checked.scalar (Nat.le_trans size (by decide)),
    test_iff.mpr ⟨checked.live ne,checked.trace⟩⟩

def denied (e : Edition) (p : Category) (ss : Strings) :=
  ss.flatten.all Sets.scalar && decide (ss.flatten.length ≤ 0x110000) &&
    reject e p 8 ss.flatten

theorem denied_join (ok : denied e p ss = true) :
    close ss ∧ Input ss.flatten ∧ test e p ss.flatten = false := by
  obtain ⟨pre,fail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,short⟩ := Bool.and_eq_true_iff.mp pre
  refine ⟨Sets.joined _,input valid (of_decide_eq_true short),?_⟩
  cases h : test e p ss.flatten with
  | false => rfl
  | true => exact False.elim (no_match fail (test_iff.mp h))

end JsProof.RegExp.Emoji

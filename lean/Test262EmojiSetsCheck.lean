import Test262EmojiSetsPiece

/-! The included harness tests each joined list first. Prove these
actual branches. Every positive item would pass independently as well.
The negative fallback loop is unreachable on a certified Script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.EmojiSets
open RegExp.Emoji

def Denied (e : Edition) (p : Category) : Option Strings → Prop
  | none => True
  | some ss => printable ss = true ∧ RegExp.Emoji.close ss ∧ Input ss.flatten ∧
      test e p ss.flatten = false

structure Returns (e : Edition) (s : Program) : Prop where
  safe : printable s.positive = true
  each : Accepted e s.category s.positive
  joinedText : RegExp.Emoji.close s.positive
  input : Input s.positive.flatten
  success : test e s.category s.positive.flatten = true
  failure : Denied e s.category s.negative

theorem absent (ok : negatives e p no = true) : Denied e p no := by
  cases no with
  | none => exact True.intro
  | some ss =>
    obtain ⟨safe,bad⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨safe,denied_join bad⟩

theorem returns (ok : Program.check s e = true) : Returns e s := by
  obtain ⟨pre,no⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨good,limit⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨initial,all⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨nonempty,safe⟩ := Bool.and_eq_true_iff.mp initial
  have ne : s.positive ≠ [] := by intro h;rw [h] at nonempty;cases nonempty
  obtain ⟨text,seen,ran⟩ := joined all ne (of_decide_eq_true limit)
  exact ⟨safe,accepted all,text,seen,ran,absent no⟩

theorem completed (s : Snapshot e) (ok : s.check = true) :
    ∃ p : Program, s.source = p.source ∧ Returns e p := by
  obtain ⟨ss,len,yes,spelled⟩ := s.yes.valid
  refine ⟨⟨s.category,ss,s.no⟩,?_,returns ?_⟩
  · unfold Snapshot.source
    rw [spelled]
    rfl
  · change (positives e s.category ss && decide (ss.length ≤ 4096) &&
      negatives e s.category s.no) = true
    rw [len,yes]
    exact ok

end JsProof.Test262.EmojiSets

import ObjectRegExpEscapeAll

/-! A single interval certificate works for every mode. Chunk boundaries
in regExpUtils.js cannot change a single matched code unit. The full
positive repetition and the negative search use distinct judgments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Objects.EscapedClasses
open Values (Text)
open JsProof.RegExp.Property (Packed Block Atom text)
open RegExpFold (Alphabet)
open JsProof.Test262.Unicode (Ranges)

open JsProof.RegExp.Property (Succeeds pieces chunked passes fits_sound noEmpty)

def allowed (b : Block) (e : Escape) (want : Bool) :=
  decide (b.single.length ≤ 10000) && b.ok (required e want).atom

structure Validated (b : Block) (e : Escape) (want : Bool) : Prop where
  lone : b.single.length ≤ 10000
  helper : Succeeds (required e want).atom b
  result : ∀ m, Matched m e want (text b.points) ↔ want = true
  chunks : ∀ parts : List (List Nat), parts.flatten = b.points →
    ∀ m, Matched m e want (pieces parts) ↔ want = true

theorem validated (ok : allowed b e want = true) : Validated b e want := by
  obtain ⟨lone,block⟩ := Bool.and_eq_true_iff.mp ok
  have helper := passes block
  have nonempty : text b.points ≠ [] := fun h => noEmpty (h ▸ helper.whole)
  obtain ⟨_,fit⟩ := Bool.and_eq_true_iff.mp block
  have results (m) := test m (fits_sound fit) nonempty
  refine ⟨of_decide_eq_true lone,helper,results,?_⟩
  intro chunks eq m
  rw [chunked,eq]
  exact results m

end JsProof.Objects.EscapedClasses

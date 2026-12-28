import Test262RegExpEscapeParts

/-! The original join is a right fold over every slice. To avoid
repeated kernel construction of large suffixes, check literal UTF-8
concatenations in a balanced tree, and recover the same join.
The byte proofs use only the underlying list operations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeParts
open RegExpModifierParts (join Slice)

theorem text_assoc (a b c : String) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact List.append_assoc _ _ _

theorem text_end (a : String) : a ++ "" = a := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact List.append_nil _

def spelling (bs : List Block) := join ((bs.map Block.source).map Slice.text)

theorem joined (xs ys : List Block) : spelling (xs ++ ys) = spelling xs ++ spelling ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have cons (tail : List Block) :
        spelling (b :: tail) = b.source.text ++ spelling tail := rfl
    rw [List.cons_append,cons,cons,ih,text_assoc]

structure Spells (bs : List Block) (s : String) : Prop where
  exact : s = spelling bs

theorem Spells.single (b : Block) : Spells [b] b.source.text :=
  ⟨(text_end b.source.text).symm⟩

theorem Spells.pair (l : Spells xs x) (r : Spells ys y) (ok : x ++ y = z) :
    Spells (xs ++ ys) z := ⟨by rw [joined,← l.exact,← r.exact,ok]⟩

end JsProof.Test262.RegExpEscapeParts

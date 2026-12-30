import Test262EmojiSetsSource

/-! Reify data for small positive blocks. Each block certifies the
membership of all its rows and the exact characters, including whether
a leading comma is required. A balanced tree combines the blocks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.EmojiSets
open RegExp.Emoji
open RegExp.Property.Spelling (part)

def Block (e : Edition) (p : Category) (first : Bool) (n : Nat) (chunk : String) :=
  ∃ ss : Strings, ss.length = n ∧ positives e p ss = true ∧ chunk = part literal first ss

structure Piece (e : Edition) (p : Category) (first : Bool) where
  count : Nat
  value : String
  valid : Block e p first count value

def leaf (e : Edition) (p : Category) (first : Bool) (ss : Strings)
    (n : Nat) (chunk : String)
    (size : ss.length = n) (ok : positives e p ss = true)
    (spelled : part literal first ss = chunk) : Piece e p first :=
  ⟨n,chunk,ss,size,ok,spelled.symm⟩

theorem append {e : Edition} {p : Category} {first : Bool}
    (a : Block e p first n left) (b : Block e p false m right) :
    Block e p first (n+m) (left ++ right) := by
  obtain ⟨xs,lenX,firstOK,firstText⟩ := a
  obtain ⟨ys,lenY,secondOK,secondText⟩ := b
  obtain ⟨x,wordsX⟩ := Bool.and_eq_true_iff.mp firstOK
  obtain ⟨y,wordsY⟩ := Bool.and_eq_true_iff.mp secondOK
  obtain ⟨begun,printX⟩ := Bool.and_eq_true_iff.mp x
  obtain ⟨_,printY⟩ := Bool.and_eq_true_iff.mp y
  have ne := (Bool.not_eq_true' _).mp begun
  refine ⟨xs ++ ys,by rw [List.length_append,lenX,lenY],?_,
    RegExp.Property.Spelling.join firstText secondText ne⟩
  have more : (xs ++ ys).isEmpty = false := by
    cases xs with
    | nil => cases ne
    | cons => rfl
  unfold positives
  unfold printable at *
  unfold words at *
  rw [more,List.all_append,List.all_append,printX,printY,wordsX,wordsY]
  rfl

def pair (e : Edition) (p : Category) (first : Bool) (a : Piece e p first)
    (b : Piece e p false) : Piece e p first :=
  ⟨a.count+b.count,a.value ++ b.value,append a.valid b.valid⟩

structure Snapshot (e : Edition) where
  category : Category
  yes : Piece e category true
  no : Option Strings

def Snapshot.source (s : Snapshot e) :=
  body s.category s.yes.value s.no

def Snapshot.check (s : Snapshot e) :=
  decide (s.yes.count ≤ 4096) && negatives e s.category s.no

end JsProof.Test262.EmojiSets

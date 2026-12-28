import Test262ArrayRatingsGrouping

/-!
The full reducer concatenates names. The compact reducer compares
slice(0,1) with the previous slice(-1), using UTF-16 indices. Equal
adjacent initials collapse even across block or rating boundaries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

def finalUnit (s : Text) := s.drop (s.length - 1)

theorem final_append (s : Text) (c : Nat) : finalUnit (s ++ [c]) = [c] := by
  rw [finalUnit,List.length_append,List.length_singleton,Nat.add_sub_cancel,List.drop_left]

def next (s : Text) (c : Nat) := if finalUnit s = [c] then s else s ++ [c]

theorem next_last (s : Text) (c : Nat) : finalUnit (next s c) = [c] := by
  rw [next]
  split
  · assumption
  · exact final_append s c

def step (compact : Bool) (s : Text) (row : Row) :=
  if compact then
    let letter := row.name.take 1
    if finalUnit s = letter then s else s ++ letter
  else s ++ row.name

def reduce (compact : Bool) (s : Text) : List Row → Text
  | [] => s
  | r::rs => reduce compact (step compact s r) rs

def compress (compact : Bool) (s : Text) (b : Block) :=
  if compact then next s b.nameHead else s ++ [b.nameHead]

def foldBlocks (compact : Bool) (s : Text) : List Block → Text
  | [] => s
  | b::bs => foldBlocks compact (compress compact s b) bs

def result (compact : Bool) (bs : List Block) :=
  foldBlocks compact [] (buckets Block.grade bs)

theorem reduce_append (compact : Bool) (s : Text) (xs ys : List Row) :
    reduce compact s (xs ++ ys) = reduce compact (reduce compact s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,reduce,ih]

theorem same_run {s : Text} {b : Block} (last : finalUnit s = [b.nameHead]) (i n : Nat) :
    reduce true s (b.emit i n) = s := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Block.emit,reduce]
    change reduce true (next s b.nameHead) _ = s
    rw [next,ite_eq_left last,ih]

theorem summarize {b : Block} {compact} (valid : b.ok compact = true) (s : Text) :
    reduce compact s b.rows = compress compact s b := by
  have ok := of_decide_eq_true valid
  cases compact with
  | true =>
    rw [Block.rows]
    cases n : b.count with
    | zero => exact False.elim ((Nat.ne_of_gt ok.2.2.1) n)
    | succ n =>
      rw [Block.emit,reduce]
      exact same_run (b:=b) (next_last _ _) _ _
  | false =>
    rcases ok.2.2.2.2 with bad | ⟨width,count⟩
    · cases bad
    · rw [Block.rows,count,Block.emit,Block.emit,reduce,reduce]
      change s ++ ((b.row b.start).name) = s ++ [b.nameHead]
      rw [Block.row,Row.name]
      dsimp only
      rw [width]
      rfl

theorem equivalent {bs : List Block} {compact} (ok : bs.all (Block.ok compact) = true)
    (s : Text) : reduce compact s (expand bs) = foldBlocks compact s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [expand,reduce_append,summarize ok.1,foldBlocks,ih ok.2]

theorem folded {bs : List Block} {compact} (ok : bs.all (Block.ok compact) = true) :
    reduce compact [] ((sortedRows Row.grade (expand bs)).map Prod.snd) = result compact bs := by
  rw [(dense_sort bs).2.1,equivalent (valid_sorted ok)]
  rfl
end JsProof.Test262.ArrayRatings

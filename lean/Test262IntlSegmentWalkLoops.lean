import ObjectIntlSegmentWalk

/-!
Nested for-of starts a fresh cursor after each outer yield. The projection keeps the actual segment strings, repeated separator writes and terminal next() calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentWalk
open Values Objects


open Intl.SegmentWalk

def singles : Text → List Piece
  | [] => []
  | x::xs => ⟨x,[],false⟩ :: singles xs

theorem flattened (s) : flatten (singles s) = s := by
  induction s with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c) ih

def eachPair (a : Entry) : List Entry → Text
  | [] => []
  | b::bs => a.segment ++ b.segment ++ eachPair a bs

def rows (bs : List Entry) : List Entry → Text
  | [] => []
  | a::as' => eachPair a bs ++ 58 :: rows bs as'

inductive Nest (s t : Text) (ps : List Piece) : Cursor → Text → Prop
  | done {c} : next .grapheme s c = (none,c) → Nest s t ps c []
  | proceed {c e d es z rest} :
      next .grapheme s c = (some e,d) →
      Drain .grapheme t (start ps) es z → Nest s t ps d rest →
      Nest s t ps c (eachPair e es ++ 58 :: rest)

def items (s : Text) := run .grapheme s 0 (singles s)
def pairs (s t : Text) := rows (items t) (items s)

theorem nested (s t) : Nest s t (singles t) (start (singles s)) (pairs s t) := by
  have inner := (correct .grapheme t (singles t) (flattened t).symm).1
  have aux : ∀ {c es z}, Drain .grapheme s c es z →
      Nest s t (singles t) c (rows (items t) es) := by
    intro c es z outer
    induction outer with
    | done complete => exact .done complete
    | more yielded _ ih => exact .proceed yielded inner ih
  exact aux (correct .grapheme s (singles s) (flattened s).symm).1

def render : List Entry → Text
  | [] => []
  | e::es => e.segment ++ 58 :: render es

/-- There is one observation before the loop and one after each yield,
including the last yield. This is not a lookup at the advancing offset. -/
inductive Observed (s : Text) (i x : Nat) : Cursor → Text → Prop
  | finish {c} :
      containing .grapheme s i 0 (singles s) = some ⟨[x],i,s,none⟩ →
      next .grapheme s c = (none,c) → Observed s i x c []
  | proceed {c d e rest} :
      containing .grapheme s i 0 (singles s) = some ⟨[x],i,s,none⟩ →
      next .grapheme s c = (some e,d) → Observed s i x d rest →
      Observed s i x c (e.segment ++ 58::rest)

theorem observed {s i x}
    (read : containing .grapheme s i 0 (singles s) = some ⟨[x],i,s,none⟩) :
    Observed s i x (start (singles s)) (render (items s)) := by
  have aux : ∀ {c es z}, Drain .grapheme s c es z → Observed s i x c (render es) := by
    intro c es z d
    induction d with
    | done h => exact .finish read h
    | more h _ ih => exact .proceed read h ih
  exact aux (correct .grapheme s (singles s) (flattened s).symm).1

def codeUnit : Text → Nat → Option Nat
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => codeUnit xs i

theorem readable {s : Text} {i} (h : i < s.length) : ∃ x, codeUnit s i = some x := by
  induction s generalizing i with
  | nil => exact (Nat.not_lt_zero i h).elim
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x,rfl⟩
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

theorem located (s : Text) (i : Nat) {x : Nat} (read : codeUnit s i = some x) :
    containing .grapheme s i 0 (singles s) = some ⟨[x],i,s,none⟩ := by
  have aux : ∀ (t : Text) (j k : Nat), codeUnit t j = some x →
      containing .grapheme s (k+j) k (singles t) = some ⟨[x],k+j,s,none⟩ := by
    intro t
    induction t with
    | nil => intro j k h; cases h
    | cons a t ih =>
      intro j k h
      rw [singles,containing,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))]
      have unit : (Piece.mk a [] false).text.length = 1 := rfl
      rw [unit]
      cases j with
      | zero =>
        change some a = some x at h
        cases h
        rw [ite_eq_left (show k+0 < k+1 from Nat.lt_succ_self k)]
        rfl
      | succ j =>
        have le : k+1 ≤ k+(j+1) := Nat.add_le_add_left (Nat.succ_pos _) _
        rw [ite_eq_right (Nat.not_lt_of_ge le)]
        have out := ih j (k+1) h
        rw [Nat.add_assoc, Nat.add_comm 1 j] at out
        exact out
  have out := aux s i 0 read
  rw [Nat.zero_add] at out
  exact out

def copies (t : Text) : Nat → Text
  | 0 => []
  | n+1 => t ++ copies t n

inductive Checked (s : Text) : Nat → Nat → Text → Prop
  | done {i} : i = s.length → Checked s i 0 []
  | more {i x k tail} : i < s.length → codeUnit s i = some x →
      Observed s i x (start (singles s)) (render (items s)) →
      Checked s (i+1) k tail → Checked s i (k+1) (render (items s) ++ tail)

theorem checked (s : Text) (i n : Nat) (h : i+n = s.length) :
    Checked s i n (copies (render (items s)) n) := by
  induction n generalizing i with
  | zero => exact .done h
  | succ n ih =>
    have lt : i < s.length := by rw [← h]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    obtain ⟨_,read⟩ := readable lt
    refine .more lt read (observed (located s i read)) (ih _ ?_)
    rw [Nat.add_assoc,Nat.add_comm 1 n]
    exact h

end JsProof.Test262.IntlSegmentWalk

import ObjectRegExpFoldPlus

/-! Decode concatenated scalar values without accidentally combining
surrogates. Compute the consumed slice in the original UTF-16 index
space. The search starts at zero for both RegExp editions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
namespace JsProof.Objects.RegExpRunPlus
open Values (Text)
open RegExpSimple (Edition fold compiled)
open RegExpUnicode (points units)
open Strings.Iteration (split)
open RegExpUnicode (offset locate)
open RegExpCore (Hit)

abbrev Scalar (n : Nat) := n < 0x110000 ∧ ¬(0xD800 ≤ n ∧ n < 0xE000)
def Scalars (xs : Text) := ∀ n ∈ xs, Scalar n

theorem one (v : Scalar c) (s : Text) :
    points (split (Text.encode c ++ s)) = c :: points (split s) := by
  unfold Text.encode
  split
  next =>
    exact (RegExpUnicode.single (u := c) (s := s) (fun _ _ _ bad => v.2
      ⟨bad.1,Nat.lt_trans bad.2.1 (by decide)⟩)).1
  next large =>
    have lo := Nat.le_of_not_lt large
    have paired := (RegExpUnicode.paired (s := s) (Text.encoded_pair lo v.1)).1
    unfold Text.pairPoint at paired
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_comm,Nat.div_add_mod,
      Nat.sub_add_cancel lo] at paired
    exact paired

theorem roundtrip (v : Scalars xs) :
    points (split (units xs)) = xs ∧ Text.Valid (units xs) ∧ (units xs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => exact ⟨rfl,(fun _ no => nomatch no),Nat.le_refl 0⟩
  | cons c cs ih =>
    have head := v c (.head _)
    obtain ⟨ps,text,len⟩ := ih (fun n mem => v n (.tail c mem))
    have bound : (Text.encode c).length ≤ 2 := by
      unfold Text.encode
      split
      · exact Nat.le_succ 1
      · exact Nat.le_refl 2
    rw [units,one head,ps,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 2]
    exact ⟨rfl,Text.valid_append.mpr ⟨Text.encode_valid head.1,text⟩,Nat.add_le_add bound len⟩

theorem sentinels (v : Scalars xs) : Scalars (delimit xs) := by
  intro n mem
  cases mem with
  | head => decide
  | tail _ found =>
    rcases List.mem_append.mp found with inner | last
    · exact v n inner
    · have q : n = 62 := List.mem_singleton.mp last
      subst n
      decide

def subject (xs : Text) := units (delimit xs)

theorem surrounded (xs : Text) : subject xs = 60 :: (units xs ++ [62]) := by
  have ending : units (xs ++ [62]) = units xs ++ [62] := by
    induction xs with
    | nil => rfl
    | cons u us ih => rw [List.cons_append,units,ih,units,List.append_assoc]
  unfold subject delimit
  rw [units,ending]
  rfl

theorem zero (s : Text) : locate (split s) 0 = 0 := by
  have good := RegExpUnicode.positive s
  cases eq : split s with
  | nil => rfl
  | cons hd tl =>
    rw [eq] at good
    rw [locate,ite_eq_left (good _ (.head _))]

def restored (book : RegExpUnicode.Edition) (xs : Text) :=
  RegExpUnicode.result book (subject xs) (split (subject xs)) 0 (hit xs 62)

theorem matched (ok : Matches e c (c :: cs)) (v : Scalars (c :: cs))
    (book : RegExpUnicode.Edition) (last : Values.Number) :
    RegExpUnicode.Selected book (pattern e c (c :: cs)) (subject (c :: cs)) last
      (some (restored book (c :: cs))) := by
  let xs := c :: cs
  unfold RegExpUnicode.Selected
  dsimp only
  rw [show (pattern e c xs).start last = 0 from rfl,ite_eq_left (Nat.zero_le _),zero,List.drop_zero]
  refine ⟨some (hit xs 62),?_,rfl⟩
  rw [show points (split (subject xs)) = delimit xs from (roundtrip (sentinels v)).1]
  exact selection ok

theorem interval (book : RegExpUnicode.Edition) (v : Scalars xs) :
    (restored book xs).full = .primitive (.text (units xs)) := by
  have eq : offset (split (subject xs)) (locate (split (subject xs)) 0) = 0 := by
    rw [zero];rfl
  have text := roundtrip (sentinels v)
  have bound := RegExpUnicode.capture text.2.1 1 xs.length
  dsimp only at bound
  rw [text.1] at bound
  have cut : ((delimit xs).drop 1).take xs.length = xs := by
    change (xs ++ [62]).take xs.length = _
    exact List.take_left
  rw [cut] at bound
  unfold restored Hit.full RegExpUnicode.result
  dsimp only
  rw [RegExpUnicode.aligned eq]
  exact congrArg (fun s => Value.primitive (.text s)) bound.symm

end JsProof.Objects.RegExpRunPlus

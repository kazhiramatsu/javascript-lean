import ObjectStringIterator
import ObjectRegExpAdvance

/-! ECMA-262 (2025) §§6.1.4, 11.1.4 and 22.2.7.2. StringToCodePoints
uses the same segmentation as the String iterator. The segments retain
their original UTF-16 units. No replacement of lone surrogates occurs. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnicode
open Values (Text)
open Strings.Iteration (split Drains roundtrip)
open Strings.Unicode (encode_pair)

abbrev Segments := List Text

def point : Text → Nat
  | [u,v] => Text.pairPoint u v
  | u :: _ => u
  | [] => 0

def points (xs : Segments) := xs.map point

def units : List Nat → Text
  | [] => []
  | u :: xs => Text.encode u ++ units xs

def Exact (xs : Segments) := ∀ c ∈ xs, Text.encode (point c) = c

def checked (s : Text) := s.all (fun u => decide (u < 65536))

theorem valid (ok : checked s = true) : Text.Valid s := by
  intro u mem
  unfold checked at ok
  induction s with
  | nil => cases mem
  | cons head tail ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases mem with
    | head => exact of_decide_eq_true first
    | tail _ member => exact ih rest member

theorem exact_segments (ok : Text.Valid s) : Exact (split s) := by
  induction s using split.induct with
  | case1 => intro c member;cases member
  | case2 u =>
    have valid := Text.valid_singleton.mp ok
    intro c member
    cases member with
    | head => exact ite_eq_left valid
    | tail _ no => cases no
  | case3 u v tail yes ih =>
    rw [split,ite_eq_left yes]
    intro c member
    cases member with
    | head => exact encode_pair yes
    | tail _ rest =>
      exact ih (fun _ h => ok _ (.tail _ (.tail _ h))) _ rest
  | case4 u v tail no ih =>
    rw [split,ite_eq_right no]
    intro c member
    cases member with
    | head => exact ite_eq_left (ok _ (.head _))
    | tail _ rest => exact ih (fun _ h => ok _ (.tail _ h)) _ rest

variable {xs : Segments}

theorem Exact.tail (ok : Exact (c :: xs)) : Exact xs :=
  fun _ h => ok _ (.tail _ h)

theorem Exact.inverse (ok : Exact xs) : units (points xs) = xs.flatten := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    change Text.encode (point c) ++ units (points rest) = _
    rw [List.flatten_cons,ok c (.head _),ih ok.tail]

theorem own_units (ok : Text.Valid s) : units (points (split s)) = s :=
  (exact_segments ok).inverse.trans (roundtrip s)

theorem Exact.take (ok : Exact xs) (n : Nat) : units ((points xs).take n) =
    (xs.take n).flatten := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons c rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change Text.encode (point c) ++ units ((points rest).take n) = _
      rw [List.take_succ_cons,List.flatten_cons,ok c (.head _),ih ok.tail]

theorem Exact.slice (ok : Exact xs) (start width : Nat) :
    units (((points xs).drop start).take width) = ((xs.drop start).take width).flatten := by
  induction xs generalizing start with
  | nil => cases start <;> cases width <;> rfl
  | cons c rest ih =>
    cases start with
    | zero => exact ok.take _
    | succ start => exact ih ok.tail _

theorem paired (yes : Text.SurrogatePair u v) (s : Text) :
    points (split (u :: v :: s)) = Text.pairPoint u v :: points (split s) ∧
      RegExpExec.advance (u :: v :: s) 0 true = 2 := by
  rw [split,ite_eq_left yes]
  exact ⟨rfl,(RegExpExec.pair rfl rfl yes).1⟩

theorem single (absent : ∀ v ys, s = v :: ys → ¬Text.SurrogatePair u v) :
    points (split (u :: s)) = u :: points (split s) ∧
      RegExpExec.advance (u :: s) 0 true = 1 := by
  cases s with
  | nil => exact ⟨rfl,rfl⟩
  | cons v rest =>
    have no := absent v rest rfl
    rw [split,ite_eq_right no]
    change _ ∧ (if true && decide (Text.SurrogatePair u v) then 2 else 1) = 1
    rw [decide_eq_false no]
    exact ⟨rfl,rfl⟩

end JsProof.Objects.RegExpUnicode

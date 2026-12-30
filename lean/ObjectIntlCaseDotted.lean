import ObjectIntlCaseCall

/-!
Lithuanian uppercasing suppresses COMBINING DOT ABOVE after an original
Soft_Dotted character even across a sequence of unchanged marks whose
combining classes are neither 0 nor 230. The proof quantifies over all
such intervening lists, including supplementary characters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Strings.SpecialCase
open Casing (Points Direction decode units point)
open Values (Text)
namespace Dot

inductive Keeps : Points → Prop
  | nil : Keeps []
  | cons : passes m → m ≠ 0x307 → Direction.upper.table.read m = [m] → Keeps ms →
      Keeps (m::ms)

variable {ms before : Points} {x : Nat}

theorem ordinary (h : x ≠ 0x307 ∨ afterSoft before = false) (rest : Points) :
    convert .lithuanian .upper before x rest = Direction.upper.table.read x := by
  have no : ¬(x = 0x307 ∧ afterSoft before = true) := fun yes =>
    Or.elim h (fun n => n yes.1) (fun n => Bool.noConfusion (n.symm.trans yes.2))
  change (baltic .upper before x rest).getD (point .upper before x rest) = _
  rw [baltic,ite_eq_right no];rfl

theorem finish (gap : Keeps ms) (active : Reaches soft before) :
    scan .lithuanian .upper before (ms ++ [0x307]) = ms := by
  induction gap generalizing before with
  | nil =>
    change convert .lithuanian .upper before 0x307 [] ++ [] = []
    rw [dot_removed _ active];rfl
  | cons pass clean steady _ ih =>
    rw [List.cons_append,scan,ordinary (.inl clean),steady,ih (.skip pass active)]
    rfl

theorem attach (xs ys : Points) : units (xs ++ ys) = units xs ++ units ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,units,units,ih,List.append_assoc]

theorem points (starter : soft x = true) (gap : Keeps ms) :
    scan .lithuanian .upper [] (x::(ms ++ [0x307])) =
      scan .undetermined .upper [] [x] ++ ms := by
  rw [scan,ordinary (.inr rfl),finish gap (.hit starter)]
  change _ = (Direction.upper.table.read x ++ []) ++ ms
  rw [List.append_nil]

theorem transformed {s : Text} (single : decode s = [x]) (starter : soft x = true)
    (gap : Keeps ms)
    (appended : decode (s ++ (units ms ++ [0x307])) = x::(ms ++ [0x307])) :
    Transformed .lithuanian .upper (s ++ (units ms ++ [0x307]))
      (transform .undetermined .upper s ++ units ms) := by
  apply transform_iff.mp
  rw [transform,appended,points starter gap,attach,transform,single]

inductive Gap where
  | empty | below | oblique
  deriving DecidableEq, Repr, Lean.ToExpr

def Gap.marks : Gap → Points
  | .empty => []
  | .below => [0x323]
  | .oblique => [0x101fd]

def Gap.between (g : Gap) : Text := units g.marks
def Gap.suffix (g : Gap) := g.between ++ [0x307]

theorem Gap.keeps (g : Gap) : Keeps g.marks := by
  cases g with
  | empty => exact .nil
  | below => exact .cons (not_blocked.mp rfl) (by decide) rfl .nil
  | oblique => exact .cons (not_blocked.mp rfl) (by decide) rfl .nil

def opportunities : List Gap := [.empty,.below,.oblique]

theorem Gap.member (g : Gap) : g ∈ opportunities := by
  cases g with
  | empty => exact .head _
  | below => exact .tail _ (.head _)
  | oblique => exact .tail _ (.tail _ (.head _))

end Dot

end JsProof.Objects.Strings.SpecialCase

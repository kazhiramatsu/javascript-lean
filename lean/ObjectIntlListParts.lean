import ObjectIntlStringItems
import ObjectArrayCreate

/-!
ECMA-402 §§14.2.3 and 14.5.2–4. A template uses each placeholder
exactly once. The recommendation that {0} precede {1} is not imposed.
Selection of the template by locale and context remains a parameter.
A combination adds one element and no more than three literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ListParts
open Values (Text)
inductive Part where
  | element (value : Text)
  | literal (value : Text)
  deriving Repr, DecidableEq

def Part.value : Part → Text
  | .element s | .literal s => s

abbrev Parts := List Part

structure Template where
  reverse : Bool := false
  leading : Text := []
  between : Text := []
  trailing : Text := []

inductive Position where
  | pair | start | middle | last
  deriving Repr, DecidableEq

abbrev Select := Position → Text → Parts → Template
def fragment : Text → Parts
  | [] => []
  | x::xs => [.literal (x::xs)]

def combine (pattern : Template) (head : Text) (tail : Parts) :=
  let first := [Part.element head]
  let left := if pattern.reverse then tail else first
  let right := if pattern.reverse then first else tail
  fragment pattern.leading ++ left ++ fragment pattern.between ++ right ++ fragment pattern.trailing

def loc (outer : Bool) : StringList.Items → Position
  | [_] => if outer then .pair else .last
  | _ => if outer then .start else .middle

def parts (select : Select) (outer : Bool) : StringList.Items → Parts
  | [] => []
  | [s] => [.element s]
  | s::t::more =>
    let tail := parts select false (t::more)
    combine (select (loc outer (t::more)) s tail) s tail

def format (select : Select) (items : StringList.Items) :=
  ((parts select true items).map Part.value).flatten

theorem space (s : Text) : (fragment s).length ≤ 1 := by
  cases s with
  | nil => exact Nat.zero_le _
  | cons => exact Nat.le_refl _

theorem small (p : Template) (s : Text) (xs : Parts) :
    (combine p s xs).length ≤ xs.length + 4 := by
  have mid := space p.between
  have last := space p.trailing
  have head := space p.leading
  unfold combine
  dsimp only
  rw [List.length_append,List.length_append,List.length_append,List.length_append]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add head (Nat.le_refl _)) mid) (Nat.le_refl _)) last) ?_
  cases r : p.reverse with
  | true =>
    change 1 + xs.length + 1 + 1 + 1 ≤ _
    rw [Nat.add_comm 1 xs.length]
    exact Nat.le_refl _
  | false =>
    change 1 + 1 + 1 + xs.length + 1 ≤ _
    rw [Nat.add_comm (1+1+1) xs.length]
    exact Nat.le_refl _

theorem bounded (select : Select) (outer : Bool) (items : StringList.Items) :
    (parts select outer items).length ≤ 4 * items.length := by
  induction items generalizing outer with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    cases tail with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons next more =>
      rw [parts,List.length_cons,Nat.mul_succ]
      exact Nat.le_trans (small ..) (Nat.add_le_add_right (ih false) _)

theorem capacity {xs : StringList.Items} (select : Select) (length : xs.length ≤ 8) :
    (parts select true xs).length ≤ Arrays.maxLength :=
  Nat.le_trans (bounded ..) (Nat.le_trans (Nat.mul_le_mul_left 4 length) (by decide))

end JsProof.Objects.Intl.ListParts

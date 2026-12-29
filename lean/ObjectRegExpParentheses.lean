import ObjectRegExpTake
import ObjectRegExpSearch

/-! Optional parenthesized text at the end of an unflagged regexp.
A nonempty single line may contain other parentheses and lone UTF-16
surrogates. Greedy backtracking can leave the final ')' for the literal.
No claim is made about the contents of the capture. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Objects.RegExpCore.Consumption
open Values (Text Number)

def simple (u : Nat) := Pattern.one ⟨[.atom (.literal u)],false⟩
def dot := Pattern.one ⟨[.atom (.dot false)],false⟩
def dots : Repeat := ⟨compile false dot,[],true⟩

def body (i : Nat) :=
  Pattern.group i (.seq (.seq (.seq (simple 32) (simple 40))
    (.times 1 none true dot)) (simple 41))

def suffix (i : Nat) := Pattern.times 0 (some 1) true (body i)
def wrapped (s : Text) : Text := 32::40::(s ++ [41])
def singleLine (s : Text) := s.all (RegExpUnit.Atom.dot false).accept

theorem char {u : Nat} {t : Text} :
    Consumes (compile false (simple u)) false (u::t) t := by
  apply atom (test := Class.accepts ⟨[.atom (.literal u)],false⟩ false)
  change (decide (u = u) || (false && _) || false) = true
  rw [decide_eq_true rfl]
  rfl

theorem anyChar {u : Nat} {t : Text} (ok : (RegExpUnit.Atom.dot false).accept u = true) :
    Consumes dots.body false (u::t) t := by
  apply atom (test := Class.accepts ⟨[.atom (.dot false)],false⟩ false)
  change ((RegExpUnit.Atom.dot false).accept u || (false && _) || false) = true
  rw [ok];rfl

theorem manyChars {s t : Text} (ok : singleLine s = true) :
    Consumes (dots.run 0 none) false (s++t) t := by
  induction s with
  | nil => exact stop (compiled false dot) rfl (by intro h; cases h) _ _
  | cons u s ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact another (compiled false dot) rfl (by intro h; cases h) (anyChar head)
      (Nat.succ_ne_self _) (ih tail)

theorem someChars {s t : Text} (nonempty : s ≠ []) (ok : singleLine s = true) :
    Consumes (dots.run 1 none) false (s++t) t := by
  cases s with
  | nil => exact False.elim (nonempty rfl)
  | cons u s =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact required (compiled false dot) (by intro h; cases h)
      (anyChar head) (manyChars tail)

theorem included (i : Nat) {s : Text} (nonempty : s ≠ []) (ok : singleLine s = true) :
    Consumes (compile false (suffix i)) false (wrapped s) [] := by
  let r : Repeat := ⟨compile false (body i), (body i).slots, true⟩
  have captures : Consumes r.body false (wrapped s) [] :=
    group i (seq (seq (seq char char) (someChars nonempty ok)) char)
  exact another (r := r) (hi := some 1) (compiled false (body i)) rfl
    (by intro h; cases h) captures (by intro h; cases h)
    (zero (r := r) (compiled false (body i)) _ _)

theorem absent (i : Nat) : Consumes (compile false (suffix i)) false [] [] :=
  stop (r := ⟨compile false (body i),(body i).slots,true⟩) (hi := some 1)
    (compiled false (body i)) rfl (by intro h; cases h) _ _

theorem extend {m : Matcher} {s : Text} {start : Bool} (a : Consumes m start s [])
    (t : Text) : Consumes m start (s++t) t := by
  intro tail x k ix eq next
  rw [List.append_assoc] at eq
  exact a _ x k ix eq next

theorem hit {s t : Text} {p : Pattern} {i : Nat} (head : take p true s = some [])
    (accepted : Consumes (compile false (suffix i)) false t []) :
    (compile false (.seq (.seq p (suffix i)) (.position true))
      (initial 0 (s++t)) some).isSome = true := by
  have full := seq (extend (taken p true s [] head) t) accepted
  refine full [] (initial 0 (s++t)) (fun y => anchor true y some) (fun _ => rfl)
    (List.append_nil _).symm ?_
  intro y eq _
  have atEnd : position true y = true := by rw [position,eq]; rfl
  rw [anchor,ite_eq_left atEnd]
  rfl

end JsProof.Objects.RegExpCore.Consumption

import Test262RegExpParse

/-! ECMA-262 (2025) §22.2.1.1 and Annex B.1.2. Only raw
single-character range endpoints are needed for this sufficient
error check. An escape can precede a faulty range, but never
supplies either endpoint here. Successive ranges cannot overlap. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFault
open Values (Text)
open Test262.RegExpSyntax (Chars)

inductive Piece where
  | unit (code : Nat)
  | escaped
  | dash
  deriving Repr, DecidableEq

def octal (c : Char) := '0' ≤ c && c ≤ '7'

def octalTail (c : Char) : Chars → Chars
  | a :: b :: tail =>
    if c ≤ '3' && octal a && octal b then tail
    else if octal a then b :: tail else a :: b :: tail
  | [a] => if octal a then [] else [a]
  | [] => []

def escapeRest : Chars → Option Chars
  | [] => none
  | 'u' :: a :: b :: c :: d :: xs => do
    guard (a ≠ '{')
    let ([_],5) ← Text.chunk '\\' ['u',a,b,c,d] | none
    return xs
  | 'x' :: a :: b :: xs => do
    let ([_],3) ← Text.chunk '\\' ['x',a,b] | none
    return xs
  | 'c' :: a :: xs => do
    guard (('A' ≤ a ∧ a ≤ 'Z') ∨ ('a' ≤ a ∧ a ≤ 'z') ∨ ('0' ≤ a ∧ a ≤ '9') ∨ a = '_')
    return xs
  | c :: xs =>
    if octal c then some (octalTail c xs)
    else if c = 'u' ∨ c = 'x' ∨ c = 'c' then none else some xs

def pieces : Nat → Chars → Option (List Piece)
  | _,[']'] | _,[']','$'] => some []
  | _,']' :: _ => none
  | k+1,'\\' :: xs => do return .escaped :: (← pieces k (← escapeRest xs))
  | k+1,'-' :: xs => do return .dash :: (← pieces k xs)
  | k+1,c :: xs => do return .unit c.toNat :: (← pieces k xs)
  | _,_ => none

/-- At the beginning of NonemptyClassRanges, a hyphen after the
range separator is itself a ClassAtom. Restrict the reclassification to
a literal left endpoint, before any overlapping ranges are possible.
The caller separately excludes Unicode sets (where -- is subtraction). -/
def headRange : List Piece → List Piece
  | .unit a :: .dash :: .dash :: xs => .unit a :: .dash :: .unit 45 :: xs
  | xs => xs

theorem headRange_interval (a : Nat) (xs : List Piece) :
    headRange (.unit a :: .dash :: .dash :: xs) =
      .unit a :: .dash :: .unit '-'.toNat :: xs := rfl

def classBody : Chars → Option (List Piece)
  | '[' :: '^' :: xs | '^' :: '[' :: '^' :: xs => (pieces xs.length xs).map headRange
  | '[' :: xs | '^' :: '[' :: xs => (pieces xs.length xs).map headRange
  | _ => none

inductive BadRange : List Piece → Nat → Nat → Prop where
  | reversed : b < a → BadRange (.unit a :: .dash :: .unit b :: xs) a b
  | afterPair : a ≤ b → BadRange xs lo hi →
      BadRange (.unit a :: .dash :: .unit b :: xs) lo hi
  | afterUnit : x ≠ .dash → xs.head? ≠ some .dash → BadRange xs lo hi →
      BadRange (x :: xs) lo hi

def descending : Nat → List Piece → Option (Nat × Nat)
  | 0 => fun _ => none
  | k+1 => fun ps =>
    match ps with
    | .unit a :: .dash :: .unit b :: xs =>
      if b < a then some (a,b) else descending k xs
    | x :: xs =>
      if x ≠ .dash ∧ xs.head? ≠ some .dash then descending k xs else none
    | [] => none

theorem range_error (ok : descending fuel ps = some (lo,hi)) : BadRange ps lo hi := by
  induction fuel generalizing ps with
  | zero => cases ps <;> cases ok
  | succ k ih =>
    rw [descending] at ok
    dsimp only at ok
    split at ok
    · split at ok
      next reversed => cases ok;exact .reversed reversed
      next ordered => exact .afterPair (Nat.le_of_not_lt ordered) (ih ok)
    · split at ok
      next apart => exact .afterUnit apart.1 apart.2 (ih ok)
      next => cases ok
    · cases ok

theorem BadRange.strict (hit : BadRange ps lo hi) : hi < lo := by
  induction hit with
  | reversed lt => exact lt
  | afterPair _ _ ih | afterUnit _ _ _ ih => exact ih

theorem BadRange.located (hit : BadRange ps lo hi) :
    ∃ left right, ps = left ++ .unit lo :: .dash :: .unit hi :: right := by
  induction hit with
  | reversed => exact ⟨[],_,rfl⟩
  | afterPair _ _ ih =>
    obtain ⟨a,b,eq⟩ := ih
    rw [eq]
    exact ⟨_ :: _ :: _ :: a,b,rfl⟩
  | afterUnit _ _ _ ih =>
    obtain ⟨a,b,eq⟩ := ih
    rw [eq]
    exact ⟨_ :: a,b,rfl⟩

theorem right_hyphen {a : Nat} (gt : 45 < a) (xs : List Piece) :
    BadRange (headRange (.unit a :: .dash :: .dash :: xs)) a 45 :=
  .reversed gt

theorem skipped_range : descending 6 [.unit 97,.dash,.unit 122,.dash,.unit 98] = none := rfl

end JsProof.Objects.RegExpFault

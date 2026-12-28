import ObjectRegExpSpan
import ObjectRegExpEntry

/-! ECMA-262 (2025) §22.2.7.2. The preexisting forward matcher
consumes a list of natural numbers. In Unicode mode that input is
the list of code points. Restore all captures and positions to UTF-16
before invoking the ordinary lastIndex commit and array construction. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnicode
open Values (Text Number)
open Strings.Iteration (split roundtrip)
open RegExpCore (Code Cursor Hit initial scan Scanned last)

def captures (cs : List (Nat × Text)) := cs.map fun c => (c.1,units c.2)

def restore (s : Text) (xs : Segments) (x : Cursor) : Cursor :=
  let j := offset xs x.index
  ⟨j,s.drop j,captures x.captures⟩

theorem restored (s : Text) (xs : Segments) (x : Cursor) (i : Nat) :
    (restore s xs x).slot i = (x.slot i).map units := by
  cases x with
  | mk k rest cs =>
    dsimp only [Cursor.slot,restore,captures]
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      rw [List.map_cons,List.find?_cons,List.find?_cons]
      cases h : a.1 == i
      · exact ih
      · rfl

-- The 2025 algorithm records the current code-unit index. The later
-- normative change in tc39/ecma262#4111 snaps a successful attempt back
-- to the first code unit. All ordinary profiles select ecma2025.
inductive Edition where
  | ecma2025
  | pairStart
  deriving DecidableEq, Lean.ToExpr

def start (book : Edition) (xs : Segments) (i k : Nat) :=
  if book = .ecma2025 ∧ k = locate xs i then i else offset xs k

def result (book : Edition) (s : Text) (xs : Segments) (i : Nat) (a : Hit) : Hit :=
  let j := start book xs i a.start.index
  ⟨initial j (s.drop j),restore s xs a.stop⟩

def search (book : Edition) (p : Code) (s : Text) (v : Number) : Option Hit :=
  let i := p.start v
  if i ≤ s.length then
    let xs := split s
    let k := locate xs i
    (scan p k ((points xs).drop k)).map (result book s xs i)
  else none

def Selected (book : Edition) (p : Code) (s : Text) (v : Number) (r : Option Hit) :=
  let i := p.start v
  if i ≤ s.length then
    let xs := split s
    let k := locate xs i
    ∃ a, Scanned p k ((points xs).drop k) a ∧ r = a.map (result book s xs i)
  else r = none

variable {p : Code} {s : Text} {v : Number} {book : Edition} {xs : Segments}

theorem search_iff : search book p s v = r ↔ Selected book p s v r := by
  unfold search Selected
  dsimp only
  split
  · constructor
    · intro eq;exact ⟨_,RegExpCore.scan_iff.mp rfl,eq.symm⟩
    · rintro ⟨a,hit,eq⟩
      rw [RegExpCore.scan_iff.mpr hit,eq]
  · exact eq_comm

theorem exact_end (ok : Selected book p s v r) : last r ≤ s.length := by
  unfold Selected at ok
  dsimp only at ok
  split at ok
  · obtain ⟨a,_,rfl⟩ := ok
    cases a with
    | none => exact Nat.zero_le _
    | some x =>
      have h := bounded (split s) x.stop.index
      rw [roundtrip] at h
      exact h
  · rw [ok];exact Nat.zero_le _

theorem index_value (ok : Selected book p s v r) (bound : s.length ≤ ArraySearch.limit) :
    ArraySearch.truncate (.ofNat (last r)) = .natural (last r) :=
  ArraySearch.trunc_nat (Nat.le_trans (Nat.le_trans (exact_end ok) bound) (by decide))

theorem aligned (eq : offset xs (locate xs i) = i) (k : Nat) (book : Edition) :
    start book xs i k = offset xs k := by
  rw [start]
  split
  next h => rw [h.2,eq]
  next => rfl

theorem edition_agrees (ok : offset (split s) (locate (split s) (p.start v)) = p.start v) :
    search .ecma2025 p s v = search .pairStart p s v := by
  rw [search,search]
  dsimp only
  split
  · cases scan p (locate (split s) (p.start v))
        ((points (split s)).drop (locate (split s) (p.start v))) with
    | none => rfl
    | some a =>
      dsimp only [Option.map,result]
      rw [aligned ok,aligned ok]
  · rfl

theorem from_zero (zero : p.start v = 0) (s : Text) :
    search .ecma2025 p s v = search .pairStart p s v := by
  apply edition_agrees
  rw [zero]
  exact Nat.eq_zero_of_le_zero (floor_le _ _)

theorem for_pair {u v : Nat} (yes : Text.SurrogatePair u v) (tail : Text) :
    let xs := split (u :: v :: tail)
    start .ecma2025 xs 1 0 = 1 ∧ start .pairStart xs 1 0 = 0 := by
  exact ⟨ite_eq_left ⟨rfl,(inside_pair yes tail).2.1.symm⟩,rfl⟩

end JsProof.Objects.RegExpUnicode

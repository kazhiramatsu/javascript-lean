import ObjectRegExpUnicodeSearch
import ObjectRegExpIndices

/-! The unit at the requested index must be the trailing surrogate
of a real pair. The preceding segments may contain other pairs,
isolated surrogates and arbitrary BMP characters. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPair
open Values (Text)
open Strings.Iteration (split roundtrip)
open RegExpUnicode (Segments points point offset locate Edition)

structure Position where
  index : Nat
  base : Nat
  lead : Nat
  trail : Nat
  deriving Lean.ToExpr, DecidableEq, Repr

def locateAt (s : Text) (i : Nat) : Option Position := do
  let xs := split s
  let k := locate xs i
  let [u,v] :: _ := xs.drop k | none
  if Text.SurrogatePair u v ∧ i = offset xs k + 1 then
    some ⟨k,offset xs k,u,v⟩
  else none

structure Interior (s : Text) (i : Nat) (x : Position) : Prop where
  cursor : locate (split s) i = x.index
  before : offset (split s) x.index = x.base
  requested : i = x.base + 1
  pair : Text.SurrogatePair x.lead x.trail
  current : ∃ tail, (split s).drop x.index = [x.lead,x.trail] :: tail

variable {s : Text} {i : Nat} {x : Position}

theorem locate_iff : locateAt s i = some x ↔ Interior s i x := by
  unfold locateAt
  dsimp only
  constructor
  · intro ok
    split at ok
    next u v tail eq =>
      split at ok
      next yes => cases ok;exact ⟨rfl,rfl,yes.2,yes.1,tail,eq⟩
      next => cases ok
    next => cases ok
  · intro hit
    obtain ⟨tail,found⟩ := hit.current
    rw [hit.cursor,found]
    dsimp only
    rw [hit.before,ite_eq_left ⟨hit.pair,hit.requested⟩]

def Position.cp (x : Position) := Text.pairPoint x.lead x.trail
def Position.finish (x : Position) := x.base + 2
def Position.beginning (x : Position) : Edition → Nat
  | .ecma2025 => x.base + 1
  | .pairStart => x.base

theorem Interior.limit (p : Interior s i x) :
    offset (split s) (x.index + 1) = x.finish := by
  obtain ⟨tail,found⟩ := p.current
  rw [RegExpUnicode.offset_add,found,p.before]
  rfl

theorem Interior.bounds (p : Interior s i x) :
    i < x.finish ∧ x.finish ≤ s.length := by
  have h := RegExpUnicode.bounded (split s) (x.index+1)
  rw [p.limit,roundtrip] at h
  rw [p.requested]
  exact ⟨Nat.lt_succ_self _,h⟩

theorem Interior.input (p : Interior s i x) :
    ∃ suffix, (points (split s)).drop x.index = x.cp :: suffix := by
  obtain ⟨tail,found⟩ := p.current
  unfold points
  rw [← List.map_drop,found]
  exact ⟨_,rfl⟩

theorem Interior.units (p : Interior s i x) :
    ∃ rest, s.drop x.base = x.lead :: x.trail :: rest ∧ s.drop i = x.trail :: rest := by
  obtain ⟨tail,found⟩ := p.current
  have eq := RegExpUnicode.suffix (split s) x.index
  rw [p.before,roundtrip,found] at eq
  refine ⟨tail.flatten,eq,?_⟩
  rw [p.requested,← List.drop_drop,eq]
  rfl

theorem Interior.beginning (p : Interior s i x) (book : Edition) :
    RegExpUnicode.start book (split s) i x.index = x.beginning book := by
  cases book with
  | ecma2025 =>
    rw [RegExpUnicode.start,ite_eq_left ⟨rfl,p.cursor.symm⟩]
    exact p.requested
  | pairStart =>
    rw [RegExpUnicode.start,ite_eq_right (fun eq => nomatch eq.1)]
    exact p.before

end JsProof.Objects.RegExpPair

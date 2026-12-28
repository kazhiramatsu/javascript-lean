import ObjectRegExpPropertyClass

/-! Search a single character set either over code units or over
code points. Reconstruct UTF-16 offsets before publishing the match.
The first successful candidate consumes exactly one symbol. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpProperty
open Values (Text Number)
open RegExpCore (Code Hit last character character_forward)
open RegExpContext (walk Tried walk_iff)
open RegExpNamedContext (alphabet restore)
open Strings.Iteration (split)

def Rule.header (_p : Rule) : Code := ⟨.empty,0,false,false,false⟩

def Rule.search (p : Rule) (s : Text) (_v : Number) :=
  let xs := alphabet p.unicode s
  restore p.unicode s (walk (character p.permit) false 0 xs)

def Rule.Selected (p : Rule) (s : Text) (_v : Number) (r : Option Hit) :=
  let xs := alphabet p.unicode s
  ∃ a, Tried (character p.permit) false 0 xs a ∧ r = restore p.unicode s a

theorem nonstateful (p : Rule) (v : Number) : p.header.start v = 0 := rfl

variable {p : Rule} {s : Text} {r : Option Hit} {v : Number}

theorem search_iff : p.search s v = r ↔ p.Selected s v r := by
  dsimp only [Rule.search,Rule.Selected]
  constructor
  · exact fun ok => ⟨_,walk_iff.mp rfl,ok.symm⟩
  · rintro ⟨a,seen,rfl⟩
    rw [walk_iff.mpr seen]

theorem Rule.Selected.bounded (ok : p.Selected s v r) : last r ≤ s.length := by
  obtain ⟨a,seen,rfl⟩ := ok
  cases a with
  | none => rw [restore];split <;> exact Nat.zero_le _
  | some b =>
    rw [restore]
    split
    next =>
      have bound := RegExpUnicode.bounded (split s) b.stop.index
      rw [Strings.Iteration.roundtrip] at bound
      exact bound
    next units =>
      have total := (seen.bounds (character_forward _)).2.2
      rw [alphabet,ite_eq_right units,Nat.zero_add] at total
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)

theorem successful {a : Hit} (ok : Tried (character p.permit) false i xs (some a)) :
    ∃ c tail, a.start.rest = c :: tail ∧ p.Member c ∧ a.stop = a.start.advance tail := by
  generalize eq : some a = v at ok
  induction ok with
  | found h => cases eq;exact attempt.mp h
  | final | blocked => cases eq
  | retry _ _ _ ih => exact ih eq

end JsProof.Objects.RegExpProperty

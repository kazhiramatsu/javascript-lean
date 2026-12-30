import ObjectRegExpNamedRun
import ObjectRegExpDirectional

/-! Named groups in nested, directional assertions. A single search
walks units or decoded points. Each assertion may switch the direction,
but the name table remains numbered by opening parentheses. Only after
the walk are captures projected back to the original UTF-16 subject. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDirectionNames
open Values (Text)
open RegExpCore (Hit last)
open RegExpContext (walk Tried walk_iff)
open RegExpDirections (Term compile compiled)
open RegExpNamedContext (alphabet restore)
open Strings.Iteration (split)

structure Rule where
  body : Term
  names : RegExpNames.Names
  unicode : Bool
  deriving Lean.ToExpr, Repr, DecidableEq

def Rule.layout (p : Rule) : RegExpNames.Program :=
  ⟨.empty,p.names,false,p.unicode⟩

def Rule.find (p : Rule) (s : Text) :=
  let xs := alphabet p.unicode s
  restore p.unicode s (walk (compile xs {} .forward p.body) false 0 xs)

def Selected (p : Rule) (s : Text) (hit : Option Hit) :=
  let xs := alphabet p.unicode s
  ∃ r, Tried (compile xs {} .forward p.body) false 0 xs r ∧ hit = restore p.unicode s r

variable {p : Rule} {s : Text} {hit : Option Hit}

theorem search_iff : p.find s = hit ↔ Selected p s hit := by
  dsimp only [Rule.find,Selected]
  constructor
  · exact fun ok => ⟨_,walk_iff.mp rfl,ok.symm⟩
  · rintro ⟨r,seen,rfl⟩
    rw [walk_iff.mpr seen]

theorem Selected.bounded (ok : Selected p s hit) : last hit ≤ s.length := by
  obtain ⟨r,seen,rfl⟩ := ok
  cases r with
  | none => rw [restore];split <;> exact Nat.zero_le _
  | some a =>
    rw [restore]
    split
    next =>
      have bound := RegExpUnicode.bounded (split s) a.stop.index
      rw [Strings.Iteration.roundtrip] at bound
      exact bound
    next units =>
      have total := (seen.bounds (compiled _ _ _ _)).2.2
      rw [alphabet,ite_eq_right units,Nat.zero_add] at total
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)

theorem Selected.restores (ok : Selected p s hit) :
    ∃ r, Tried (compile (alphabet p.unicode s) {} .forward p.body) false 0
        (alphabet p.unicode s) r ∧ hit = restore p.unicode s r ∧
      ∀ a, r = some a → p.unicode = true →
        ∃ b, hit = some b ∧ ∀ i, b.stop.slot i = (a.stop.slot i).map RegExpUnicode.units := by
  obtain ⟨r,ran,rfl⟩ := ok
  refine ⟨r,ran,rfl,?_⟩
  intro a eq yes
  rw [eq,restore,ite_eq_left yes]
  exact ⟨_,rfl,RegExpNamedContext.restored s a⟩

end JsProof.Objects.RegExpDirectionNames

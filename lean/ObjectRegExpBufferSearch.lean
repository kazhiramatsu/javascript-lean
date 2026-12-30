import ObjectRegExpBufferMatch
import ObjectRegExpUnicodeExec

/-! Split the entire UTF-16 subject into points once per invocation.
Search can begin at a nonzero index. At every retry the assertion
matcher still consults the entire subject. Reuse the common UTF-16
location and result restoration, including the explicit edition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.RegExpBuffer
open Values (Text Number)
open RegExpCore (Cursor Matcher Forward Before)
open RegExpDirections (Dir align Aligned)

open RegExpUnicode (Edition locate points result bounded)
open RegExpContext (walk Tried walk_iff)
open RegExpCore (Code Hit last)
open Strings.Iteration (split roundtrip)

structure Rule where
  body : Piece
  global : Bool
  sticky : Bool
  multi : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Rule.header (p : Rule) : Code := ⟨.empty,0,p.global,p.sticky,false⟩

def search (book : Edition) (p : Rule) (s : Text) (v : Number) : Option Hit :=
  let i := p.header.start v
  if i ≤ s.length then
    let xs := split s
    let k := locate xs i
    (walk (compile (points xs) p.multi .forward p.body) p.sticky k ((points xs).drop k)).map (result book s xs i)
  else none

def Selected (book : Edition) (p : Rule) (s : Text) (v : Number) (r : Option Hit) :=
  let i := p.header.start v
  if i ≤ s.length then
    let xs := split s
    let k := locate xs i
    ∃ a, Tried (compile (points xs) p.multi .forward p.body) p.sticky k ((points xs).drop k) a ∧ r = a.map (result book s xs i)
  else r = none

variable {p : Rule} {s : Text} {v : Number} {book : Edition}

theorem search_iff : search book p s v = r ↔ Selected book p s v r := by
  unfold search Selected
  dsimp only
  split
  · constructor
    · intro eq;exact ⟨_,walk_iff.mp rfl,eq.symm⟩
    · rintro ⟨a,hit,eq⟩
      rw [walk_iff.mpr hit,eq]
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

end JsProof.Objects.RegExpBuffer

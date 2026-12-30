import ObjectRegExpDirectionalFold

/-! Reuse non-Unicode RegExpBuiltinExec search including the final
empty suffix and sticky failure. This matcher always starts in forward
direction. Lookbehind does not change the enclosing search bounds. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace JsProof.Objects.RegExpDirections
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Before Repeat)
open RegExpContext (Modes Mark consume consume_iff)

open RegExpContext (walk Tried walk_iff)
open RegExpCore (Code Hit last)
open Values (Number)

structure Rule where
  body : Term
  count : Nat
  global : Bool
  sticky : Bool
  modes : Modes
  deriving Repr, DecidableEq, Lean.ToExpr

def Rule.header (p : Rule) : Code :=
  ⟨.empty,p.count,p.global,p.sticky,p.modes.fold⟩

def Rule.search (p : Rule) (s : Text) (v : Number) :=
  let i := p.header.start v
  if i ≤ s.length then walk (compile s p.modes .forward p.body) p.sticky i (s.drop i) else none

def Rule.Selected (p : Rule) (s : Text) (v : Number) (r : Option Hit) :=
  let i := p.header.start v
  if i ≤ s.length then Tried (compile s p.modes .forward p.body) p.sticky i (s.drop i) r else r = none

variable {p : Rule} {s : Text} {r : Option Hit}

theorem search_iff : p.search s v = r ↔ p.Selected s v r := by
  unfold Rule.search Rule.Selected
  dsimp only
  split
  · exact walk_iff
  · exact eq_comm

theorem bounded (ok : p.Selected s v r) : last r ≤ s.length := by
  cases r with
  | none => exact Nat.zero_le _
  | some a =>
    unfold Rule.Selected at ok
    dsimp only at ok
    split at ok
    next small =>
      have total := (ok.bounds (compiled s p.modes .forward p.body)).2.2
      rw [List.length_drop,Nat.add_sub_cancel' small] at total
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)
    next => cases ok

end JsProof.Objects.RegExpDirections

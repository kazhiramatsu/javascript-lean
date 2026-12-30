import ObjectRegExpFold

/-! Extend the existing canonicalizing forward matcher with one
optional outer capture and greedy positive repetition. Captures are
cleared on every repeated entry, including the empty match check. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFold
open RegExpCore (Matcher Forward Hit Repeat Code)
open RegExpContext (walk Tried walk_iff)
open Values (Text Number)

inductive Enclosure where
  | plain
  | capture
  | repeated
  deriving Repr, Lean.ToExpr, DecidableEq

def Enclosure.count : Enclosure → Nat
  | .plain => 0
  | .capture | .repeated => 1

def Enclosure.wrap (m : Matcher) : Enclosure → Matcher
  | .plain => m
  | .capture => RegExpCore.capture 1 m
  | .repeated => (Repeat.mk (RegExpCore.capture 1 m) [1] true).run 1 none

theorem Enclosure.forward (b : Enclosure) (ok : Forward m) : Forward (b.wrap m) := by
  cases b with
  | plain => exact ok
  | capture => exact ok.capture 1
  | repeated =>
    exact Repeat.forward (r:=⟨RegExpCore.capture 1 m,[1],true⟩) (ok.capture 1) 1 none

def Rule.layout (p : Rule) (b : Enclosure) : Code :=
  {p.header with captures := b.count}

def Rule.matcher (p : Rule) (b : Enclosure) (s : Text) :=
  b.wrap (compile s p.alphabet p.mode p.body)

def Rule.find (p : Rule) (b : Enclosure) (s : Text) (n : Number) :=
  let i := p.header.start n
  if i ≤ s.length then walk (p.matcher b s) p.sticky i (s.drop i) else none

def Rule.Found (p : Rule) (b : Enclosure) (s : Text) (n : Number) (r : Option Hit) :=
  let i := p.header.start n
  if i ≤ s.length then Tried (p.matcher b s) p.sticky i (s.drop i) r else r = none

theorem find_iff {p : Rule} : p.find b s n = r ↔ p.Found b s n r := by
  unfold Rule.find Rule.Found
  dsimp only
  split
  · exact walk_iff
  · exact eq_comm

theorem plain_eq (p : Rule) (s : Text) (n : Number) : p.find .plain s n = p.search s n := rfl

theorem found_bounds {p : Rule} {b : Enclosure} {r : Hit} (hit : p.Found b s n (some r)) :
    p.header.start n ≤ r.start.index ∧ r.start.index ≤ r.stop.index ∧ r.stop.index ≤ s.length := by
  unfold Rule.Found at hit
  dsimp only at hit
  split at hit
  next small =>
    obtain ⟨first,progress,total⟩ := hit.bounds (b.forward (compiled ..))
    rw [List.length_drop,Nat.add_sub_cancel' small] at total
    exact ⟨first,progress.bounded.1,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)⟩
  next => cases hit

end JsProof.Objects.RegExpFold

import ObjectRegExpNamedMethod
import ObjectRegExpWalk

/-! Named, context-sensitive non-stateful matching. Search the
entire subject from its beginning. The matcher consumes UTF-16
units or decoded points and restores UTF-16 captures before any
groups object exists. The layout is used only for array publication. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNamedContext
open Values (Text Number)
open RegExpCore (Pattern Hit last)
open RegExpContext (Term walk Tried walk_iff compile compiled)
open Strings.Iteration (split)
open RegExpUnicode (points result)

structure Program where
  body : Term
  names : RegExpNames.Names
  unicode : Bool
  deriving Lean.ToExpr, Repr

def Program.layout (p : Program) : RegExpNames.Program :=
  ⟨.empty,p.names,false,p.unicode⟩

def alphabet (unicode : Bool) (s : Text) :=
  if unicode then points (split s) else s

def restore (unicode : Bool) (s : Text) (hit : Option Hit) :=
  if unicode then hit.map (result .ecma2025 s (split s) 0) else hit

def Program.find (p : Program) (s : Text) :=
  let xs := alphabet p.unicode s
  restore p.unicode s (walk (compile xs {} p.body) false 0 xs)

def Selected (p : Program) (s : Text) (hit : Option Hit) :=
  let xs := alphabet p.unicode s
  ∃ r, Tried (compile xs {} p.body) false 0 xs r ∧ hit = restore p.unicode s r

variable {p : Program} {s : Text} {hit : Option Hit}

theorem search_iff : p.find s = hit ↔ Selected p s hit := by
  dsimp only [Program.find,Selected]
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
      have total := (seen.bounds (compiled _ _ _)).2.2
      rw [alphabet,ite_eq_right units,Nat.zero_add] at total
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)

theorem restored (s : Text) (a : Hit) (i : Nat) :
    let r := result .ecma2025 s (split s) 0 a
    r.stop.slot i = (a.stop.slot i).map RegExpUnicode.units :=
  RegExpUnicode.restored s (split s) a.stop i

def lift (body : Pattern) (names : RegExpNames.Names) (unicode : Bool) : Program :=
  ⟨.basic body,names,unicode⟩

theorem legacy (body : Pattern) (names : RegExpNames.Names) (s : Text) (v : Number) :
    (lift body names false).find s = (RegExpNames.Program.mk body names false false).find s v := by
  let c := (RegExpNames.Program.mk body names false false).code
  change walk (RegExpCore.compile c.fold c.pattern) c.sticky 0 s = c.seek s v
  rw [RegExpContext.standard]
  change _ = (if 0 ≤ s.length then RegExpCore.scan c 0 s else none)
  rw [ite_eq_left (Nat.zero_le _)]

theorem unicode (body : Pattern) (names : RegExpNames.Names) (s : Text) (v : Number) :
    (lift body names true).find s = (RegExpNames.Program.mk body names false true).find s v := by
  let c := (RegExpNames.Program.mk body names false true).code
  let xs := split s
  have first : RegExpUnicode.locate xs 0 = 0 :=
    RegExpUnicode.locate_offset (k := 0) (RegExpUnicode.positive s) (Nat.zero_le _)
  change (walk (RegExpCore.compile c.fold c.pattern) c.sticky 0 (points xs)).map
    (result .ecma2025 s xs 0) = RegExpUnicode.search .ecma2025 c s v
  rw [RegExpContext.standard]
  change _ = (if 0 ≤ s.length then
    (RegExpCore.scan c (RegExpUnicode.locate xs 0)
      ((points xs).drop (RegExpUnicode.locate xs 0))).map (result .ecma2025 s xs 0) else none)
  rw [ite_eq_left (Nat.zero_le _),first]
  rfl

end JsProof.Objects.RegExpNamedContext

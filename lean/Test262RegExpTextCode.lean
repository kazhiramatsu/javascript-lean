import ObjectRegExpTableClass
import ObjectRegExpPropertyName
import RegExpPropertyData8
import Test262RegExpUnicodeMatchScalar

/-! Common Pattern reader for ordinary letters, dot, a single simple
character class, and a whole Script=Han escape. The same input units
are decoded into code points only in u or v mode. The global bit is
independent of the alphabet choice. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBorrowedText
open Objects
open Values (Text)
open JsProof.RegExp.Property.UCD (item132)
open RegExpCore (Pattern Member Class Code)
open RegExpProperty (listed spelling)
open RegExpUnicode (points)
open Strings.Iteration (split)

def han (neg : Bool) := RegExpTable.character item132.table neg

theorem han_checked : RegExpTable.bounded 0 0x110000 item132.table = true := by decide

theorem han_iff (valid : c < 0x110000) :
    (han neg).accepts false c = true ↔
    JsProof.RegExp.Property.Atom.accepts ⟨item132.table,neg⟩ c :=
  RegExpTable.exact_escape han_checked valid

def escape (negative : Bool) (tail : Text) : Option Pattern := do
  let 125 :: rev := tail.reverse | none
  guard (listed rev.reverse item132.names)
  return .one (han negative)

theorem escaped (ok : escape neg xs = some p) :
    ∃ name ∈ item132.names, xs = spelling name ++ [125] ∧ p = .one (han neg) := by
  unfold escape at ok
  split at ok
  next rev eq =>
    obtain ⟨_,accepted,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    unfold guard at accepted
    split at accepted
    next yes =>
      obtain ⟨name,mem,same⟩ := RegExpProperty.listed_iff.mp yes
      have closed := congrArg List.reverse eq
      rw [List.reverse_reverse,List.reverse_cons,same] at closed
      exact ⟨name,mem,closed,rfl⟩
    next => cases accepted
  next => cases ok

def single (c : Nat) :=
  decide (48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ c = 95 ∨ 97 ≤ c ∧ c ≤ 122 ∨
    128 ≤ c ∧ c < 0x110000 ∧ c ≠ 0x2028 ∧ c ≠ 0x2029)

def sequence : Text → Option Pattern
  | [] => some .empty
  | 46 :: cs => do return .seq (.one ⟨[.atom (.dot false)],false⟩) (← sequence cs)
  | c :: cs => do
    guard (single c)
    return .seq (.one ⟨[.atom (.literal c)],false⟩) (← sequence cs)

def bracket (cs : Text) : Option Pattern := do
  let 93 :: rev := cs.reverse | none
  guard (!rev.isEmpty && rev.all single)
  return .one ⟨rev.reverse.map (fun c => .atom (.literal c)),false⟩

def pattern (full : Bool) : Text → Option Pattern
  | [] => none
  | [40,63,58,41] => some .empty -- (?:)
  | 92 :: 112 :: 123 :: xs => if full then escape false xs else none
  | 92 :: 80 :: 123 :: xs => if full then escape true xs else none
  | 91 :: xs => bracket xs
  | xs => sequence xs

structure Mode where
  global : Bool
  full : Bool
  deriving Lean.ToExpr

def mode : Text → Option Mode
  | [] => some ⟨false,false⟩
  | [103] => some ⟨true,false⟩
  | [117] | [118] => some ⟨false,true⟩
  | [103,117] | [117,103] | [103,118] | [118,103] => some ⟨true,true⟩
  | _ => none

def alphabet (m : Mode) (s : Text) := if m.full then points (split s) else s

structure Literal where
  raw : Text
  flags : Text
  deriving Lean.ToExpr

structure Compiled where
  code : Code
  full : Bool

def compile (r : Literal) : Option Compiled := do
  let m ← mode r.flags
  let p ← pattern m.full (alphabet m r.raw)
  return ⟨⟨p,0,m.global,false,false⟩,m.full⟩

theorem compiled (ok : compile r = some out) :
    ∃ m, mode r.flags = some m ∧ pattern m.full (alphabet m r.raw) = some out.code.pattern ∧
      out.full = m.full ∧ out.code.global = m.global ∧ out.code.captures = 0 ∧
      out.code.sticky = false ∧ out.code.fold = false := by
  obtain ⟨m,head,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,body,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨m,head,body,rfl,rfl,rfl,rfl,rfl⟩

theorem modes (s : Text) (g : Bool) :
    mode (if g then [103,117] else [117]) = mode (if g then [103,118] else [118]) ∧
    alphabet ⟨g,true⟩ s = points (split s) ∧ alphabet ⟨g,false⟩ s = s := by
  cases g <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.RegExpBorrowedText

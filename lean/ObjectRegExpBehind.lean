import ObjectRegExpBackwardGreedy
import ObjectRegExpNamedSearch

/-! A non-stateful matcher with one numbered capture. In one form the
lookbehind itself saves a greedy capture. In the other form a backward
reference checks a capture from a preceding positive lookahead. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBehind
open Values (Text)
open RegExpCore (Class Pattern Hit Matcher Forward sequence last)
open RegExpContext (Term walk Tried walk_iff compile compiled)

def letters (cs : Text) : Class := ⟨cs.map (fun c => .atom (.literal c)),false⟩

def spelled : Text → Pattern
  | [] => .empty
  | c :: cs => .seq (.one (letters [c])) (spelled cs)

inductive Body where
  | run (positive : Bool) (chars : Text)
  | check (positive : Bool) (word tail : Text)
  deriving Lean.ToExpr, Repr, DecidableEq

structure Rule where
  body : Body
  fold : Bool
  deriving Lean.ToExpr, Repr, DecidableEq

def Rule.layout (_ : Rule) : RegExpNames.Program := ⟨.empty,[none],false,false⟩

def ahead (word : Text) : Term := .ahead true (.group 1 (.basic (spelled word)))

def matcher (s : Text) (fold : Bool) : Body → Matcher
  | .run b cs => sequence (assertion s b (captureRun ((letters cs).accepts fold) 1))
      (compile s {fold} (.seq .dot (.back 1)))
  | .check b word tail => sequence (compile s {fold} (ahead word))
      (sequence (assertion s b (reflected fold 1)) (compile s {fold} (.basic (spelled tail))))

theorem compiled_forward (s : Text) (fold : Bool) (body : Body) :
    Forward (matcher s fold body) := by
  cases body with
  | run => exact (forward _ _ _).sequence (compiled _ _ _)
  | check => exact (compiled _ _ _).sequence ((forward _ _ _).sequence (compiled _ _ _))

def Rule.find (p : Rule) (s : Text) := walk (matcher s p.fold p.body) false 0 s

def Selected (p : Rule) (s : Text) (hit : Option Hit) :=
  Tried (matcher s p.fold p.body) false 0 s hit

variable {p : Rule} {s : Text} {hit : Option Hit}

theorem search_iff : p.find s = hit ↔ Selected p s hit := walk_iff

theorem Selected.bounded (ok : Selected p s hit) : last hit ≤ s.length := by
  cases hit with
  | none => exact Nat.zero_le _
  | some a =>
    have total := (RegExpContext.Tried.bounds ok (compiled_forward _ _ _)).2.2
    rw [Nat.zero_add] at total
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)

end JsProof.Objects.RegExpBehind

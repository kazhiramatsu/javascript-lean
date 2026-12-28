import ObjectRegExpUppercase

/-! Local modifier groups compile into a matcher with an updated
record. A group never changes the mode of the following term.
Word assertions inspect both neighbours of the original subject. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFold
open Values (Text Number)
open RegExpCore (Code Matcher Cursor Forward Hit character character_forward)
open RegExpContext (Modes Mark previous walk Tried walk_iff)

inductive Element where
  | literal (unit : Nat)
  | wordClass (positive : Bool)
  | uppercase (positive : Bool)
  | dot
  deriving Repr, DecidableEq, Lean.ToExpr

def Element.accept (a : Alphabet) (m : Modes) (c : Nat) : Element → Bool
  | .literal u => decide (canon a m.fold c = canon a m.fold u)
  | .wordClass yes => word a m.fold c == yes
  | .uppercase yes => upperClass a m.fold yes c
  | .dot => (RegExpUnit.Atom.dot m.allLines).accept c

theorem class_image (ok : Allowed c) :
    (Element.wordClass yes).accept a m c = true ↔
      ∃ d, Allowed d ∧ word a m.fold d = yes ∧ canon a m.fold d = canon a m.fold c := by
  rw [Element.accept,beq_iff_eq,word_image ok]

theorem class_upper (ok : Allowed c) (a : Alphabet) (m : Modes) :
    (Element.uppercase yes).accept a m c = true ↔ Member a m.fold yes c :=
  upper_iff ok

def side (a : Alphabet) (fold : Bool) : Option Nat → Bool
  | none => false
  | some c => word a fold c

def boundary (s : Text) (a : Alphabet) (fold : Bool) (x : Cursor) :=
  side a fold (previous s x.index) != side a fold x.rest.head?

def assertion (s : Text) (a : Alphabet) (fold yes : Bool) : Matcher := fun x k =>
  if boundary s a fold x = yes then k x else none

theorem neighbours (p : Text) (u v : Nat) (s : Text) (a : Alphabet) (fold : Bool) :
    boundary (p ++ u :: v :: s) a fold ⟨p.length+1,v :: s,[]⟩ =
      (word a fold u != word a fold v) := by
  dsimp only [boundary]
  rw [RegExpContext.previous_at];rfl

theorem assertion_forward (s : Text) (a : Alphabet) (fold yes : Bool) :
    Forward (assertion s a fold yes) := by
  constructor
  · intro x k z success
    rw [assertion] at success
    split at success
    · exact ⟨x,.refl x,success⟩
    · cases success
  · intro x k t same
    rw [assertion,assertion,same x (.refl x)]

inductive Term where
  | empty
  | one (x : Element)
  | anchor (last : Bool)
  | wordEdge (positive : Bool)
  | concat (left right : Term)
  | modify (add remove : Modes) (body : Term)
  deriving Repr, DecidableEq, Lean.ToExpr

def compile (s : Text) (a : Alphabet) (m : Modes) : Term → Matcher
  | .empty => RegExpCore.epsilon
  | .one e => character (fun c => e.accept a m c)
  | .anchor last => (Mark.line last).matcher s m.multi
  | .wordEdge yes => assertion s a m.fold yes
  | .concat left right => RegExpCore.sequence (compile s a m left) (compile s a m right)
  | .modify add remove body => compile s a (m.update add remove) body

theorem compiled (s : Text) (a : Alphabet) (m : Modes) (p : Term) : Forward (compile s a m p) := by
  induction p generalizing m with
  | empty => exact RegExpCore.empty_forward
  | one => exact character_forward _
  | anchor => exact Mark.forward ..
  | wordEdge => exact assertion_forward ..
  | concat _ _ left right => exact (left m).sequence (right m)
  | modify _ _ _ ih => exact ih _

theorem scoped_tail (s : Text) (a : Alphabet) (m add remove : Modes) (p q : Term)
    (x : Cursor) (k : RegExpCore.Continue) :
    compile s a m (.concat (.modify add remove p) q) x k =
      compile s a (m.update add remove) p x (fun y => compile s a m q y k) := rfl

structure Rule where
  body : Term
  alphabet : Alphabet
  mode : Modes
  global : Bool
  sticky : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

-- Matching and canonicalization belong to compile. The header
-- supplies only cursor policy and the empty capture array.
def Rule.header (p : Rule) : Code := ⟨.empty,0,p.global,p.sticky,false⟩

def Rule.search (p : Rule) (s : Text) (v : Number) :=
  let i := p.header.start v
  if i ≤ s.length then walk (compile s p.alphabet p.mode p.body) p.sticky i (s.drop i) else none

def Rule.Selected (p : Rule) (s : Text) (v : Number) (r : Option Hit) :=
  let i := p.header.start v
  if i ≤ s.length then Tried (compile s p.alphabet p.mode p.body) p.sticky i (s.drop i) r
  else r = none

variable {p : Rule} {s : Text} {r : Option Hit}

theorem search_iff : p.search s v = r ↔ p.Selected s v r := by
  unfold Rule.search Rule.Selected
  dsimp only
  split
  · exact walk_iff
  · exact eq_comm

theorem bounded {r : Hit} (ok : p.Selected s v (some r)) :
    p.header.start v ≤ r.start.index ∧ r.start.index ≤ r.stop.index ∧
      r.stop.index ≤ s.length := by
  unfold Rule.Selected at ok
  dsimp only at ok
  split at ok
  next small =>
    obtain ⟨first,progress,total⟩ := ok.bounds (compiled ..)
    rw [List.length_drop,Nat.add_sub_cancel' small] at total
    exact ⟨first,progress.bounded.1,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)⟩
  next => cases ok

end JsProof.Objects.RegExpFold

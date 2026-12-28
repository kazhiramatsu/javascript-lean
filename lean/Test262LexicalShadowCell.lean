import Test262ClassicForCellsCell
import Test262PropertyHelper

/-!
Projection to one name at a time. A subsequent block shares the same parent, not the previous inner cell. Live and archived cells remain individually addressable, and comparisons use the harness SameValue operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalShadow
open ForOf.Lexical (Memory Environment Answer Atom Address Slot load extend)
open ClassicForCells (Cell)

structure Lane where
  outer : Atom
  inner : Atom
  deriving Lean.ToExpr

def Lane.enter (values : Lane) (fixed : Bool) : Cell :=
  ⟨⟨.initialized values.outer,[]⟩,extend [] .outer fixed,fixed,values.inner⟩

def reenter (old : Cell) (fixed : Bool) (v : Atom) : Cell :=
  ⟨old.memory,old.parent,fixed,v⟩

def read (c : Cell) := load c.memory c.env

theorem current (c : Cell) : read c = some (.normal c.value) :=
  ClassicForCells.live c

theorem outer (l : Lane) (fixed : Bool) :
    (l.enter fixed).leave = some (.normal l.outer) := rfl

theorem hidden (l : Lane) (fixed : Bool) :
    (l.enter fixed).address ≠ AsyncNamedScope.get (l.enter fixed).parent := by
  change some (Address.iteration 0) ≠ some .outer
  exact nofun

theorem retained (old : Cell) (fixed : Bool) (v : Atom) :
    old.capture.invoke (reenter old fixed v).memory = some (.normal old.value) :=
  ForOf.Lexical.preserved (ClassicForCells.live old) fixed v

theorem replaced (old : Cell) (fixed : Bool) (v : Atom) :
    let c := reenter old fixed v
    c.address ≠ old.address ∧ c.parent = old.parent ∧ read c = some (.normal v) := by
  refine ⟨?_,rfl,current _⟩
  intro clash
  have bad := Address.iteration.inj (Option.some.inj clash)
  simp only [reenter,Cell.memory,Memory.bind,List.length_append,List.length_cons,List.length_nil] at bad
  exact Nat.ne_of_lt (Nat.lt_succ_self _) bad.symm

theorem restored (l : Lane) (fixed next : Bool) (v : Atom) :
    (reenter (l.enter fixed) next v).leave = some (.normal l.outer) := rfl

def accepted (actual : Option Answer) (expected : Atom) :=
  match actual with
  | some (.normal value) => Properties.same value expected
  | _ => false

theorem accepted_iff {actual expected} :
    accepted actual expected = true ↔ actual = some (.normal expected) := by
  cases actual with
  | none => exact ⟨nofun,nofun⟩
  | some r =>
    cases r with
    | normal x =>
      rw [accepted,Properties.same_iff]
      exact ⟨fun h => (by cases h;rfl),fun h => (by cases h;rfl)⟩
    | referenceError => exact ⟨nofun,nofun⟩

structure Two where
  first : Atom
  second : Atom
  deriving Lean.ToExpr

def compare (x y : Option Answer) (wanted : Two) :=
  accepted x wanted.first && accepted y wanted.second

theorem compare_iff {x y wanted} : compare x y wanted = true ↔
    x = some (.normal wanted.first) ∧ y = some (.normal wanted.second) := by
  rw [compare,Bool.and_eq_true,accepted_iff,accepted_iff]

end JsProof.Test262.LexicalShadow

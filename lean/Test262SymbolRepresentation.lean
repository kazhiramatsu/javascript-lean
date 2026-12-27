import Test262SymbolJournal

/-! The symbolic execution uses canonical keys and private creation
steps. For every admissible earlier agent state these tokens resolve to
concrete symbol identities. SameValue, description and keyFor agree
with the corresponding concrete operations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Symbols
open Objects
open Values (Text)

inductive Token where
  | standard (c : Constant)
  | allocated (slot : Cell)
  deriving DecidableEq, Repr, Lean.ToExpr

def Token.resolve (h : Pool) : Token → Option SymbolId
  | .standard c => some c.id
  | .allocated x => find x h

def Token.key : Token → Option Text
  | .standard _ => none
  | .allocated x => x.key

def Constant.description (c : Constant) := Assignments.ascii ("Symbol." ++ c.name)

def Cell.description : Cell → Option Text
  | .prior _ => none
  | .localId _ d => d
  | .registered k => some k

def Token.description : Token → Option Text
  | .standard c => some c.description
  | .allocated x => x.description

def Token.known (hist : Journal) : Token → Bool
  | .standard _ => true
  | .allocated x => issued x hist

def description (h : Pool) (i : SymbolId) : Option Text :=
  match decode i with
  | some c => some c.description
  | none => (atId i h).bind Cell.description

theorem not_reserved (high : firstFree ≤ i) : decode i = none := by
  calc
    decode i = decode (i-firstFree+firstFree) :=
      congrArg decode (Nat.sub_add_cancel high).symm
    _ = none := rfl

theorem resolved_key {x : Token} (hit : x.resolve h = some i) : keyFor h i = x.key := by
  cases x with
  | standard => cases hit;exact well_known_miss h _
  | allocated =>
    rw [Token.resolve] at hit
    rw [keyFor,reread hit];rfl

theorem resolved_description {x : Token} (hit : x.resolve h = some i) :
    description h i = x.description := by
  cases x with
  | standard c =>
    cases hit
    rw [description,decoded];rfl
  | allocated =>
    rw [Token.resolve] at hit
    rw [description,not_reserved (limits hit).1,reread hit];rfl

theorem id_equivalence {x y : Token} (left : x.resolve h = some i) (right : y.resolve h = some j) :
    i = j ↔ x = y := by
  constructor
  · intro same;cases same
    cases x <;> cases y
    · exact congrArg Token.standard (constant_identity.mp (Option.some.inj (left.trans right.symm)))
    · cases left
      exact False.elim (Nat.not_lt_of_ge (limits right).1 (below _))
    · cases right
      exact False.elim (Nat.not_lt_of_ge (limits left).1 (below _))
    · exact congrArg Token.allocated (Option.some.inj ((reread left).symm.trans (reread right)))
  · intro same;cases same;exact Option.some.inj (left.symm.trans right)

theorem resolved_same {x y : Token} (left : x.resolve h = some i) (right : y.resolve h = some j) :
    Properties.same (.symbol i) (.symbol j) = true ↔ x = y := by
  rw [Properties.same,decide_eq_true_eq,id_equivalence left right]

theorem token_available {x : Token} (prior : Pool) (known : x.known hist = true) :
    ∃ i, x.resolve (replay prior hist) = some i := by
  cases x with
  | standard => exact ⟨_,rfl⟩
  | allocated => exact available prior (issued_iff.mp known)

structure Interprets (prior : Pool) (hist : Journal) : Prop where
  unique : Unique (replay prior hist)
  extendsState : ∃ newer, replay prior hist = newer ++ prior
  retains : ∀ x i, find x prior = some i → find x (replay prior hist) = some i
  realizes : ∀ x : Token, x.known hist = true →
    ∃ i, x.resolve (replay prior hist) = some i ∧
      keyFor (replay prior hist) i = x.key ∧ description (replay prior hist) i = x.description
  agrees : ∀ (x y : Token) i j,
    x.resolve (replay prior hist) = some i → y.resolve (replay prior hist) = some j →
      (Properties.same (.symbol i) (.symbol j) = true ↔ x = y)

theorem interprets {prior : Pool} (earlier : Earlier prior) (hist : Journal) :
    Interprets prior hist := by
  refine ⟨preserved _ earlier.1,append_only _ _,fun _ _ => extends_pool hist,?_,
    fun _ _ _ _ => resolved_same⟩
  intro x known
  obtain ⟨i,hit⟩ := token_available prior known
  exact ⟨i,hit,resolved_key hit,resolved_description hit⟩

end JsProof.Test262.Symbols

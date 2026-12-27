import Test262SymbolRealm

/-! Symbol.for and Symbol.keyFor on an agent shared by several
realms. A pool records both anonymous allocations and the registry in
reverse creation order. Only entries carrying a key participate in
the registry. Older private allocations have a separate namespace. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Symbols
open Objects
open Values (Text)

inductive Cell where
  | prior (id : Nat)
  | localId (step : Nat) (description : Option Text)
  | registered (key : Text)
  deriving DecidableEq, Repr, Lean.ToExpr

def Cell.key : Cell → Option Text
  | .registered k => some k
  | _ => none

abbrev Pool := List Cell

def next (h : Pool) : SymbolId := firstFree + h.length

def find (a : Cell) : Pool → Option SymbolId
  | [] => none
  | x :: xs => if a = x then some (next xs) else find a xs

def atId (i : SymbolId) : Pool → Option Cell
  | [] => none
  | x :: xs => if i = next xs then some x else atId i xs

def keyFor (h : Pool) (i : SymbolId) := (atId i h).bind Cell.key

def reserve (x : Cell) (h : Pool) : SymbolId × Pool :=
  match find x h with
  | some id => (id,h)
  | none => (next h,x :: h)

def intern (key : Text) (h : Pool) := reserve (.registered key) h

inductive Unique : Pool → Prop where
  | empty : Unique []
  | add : Unique xs → find x xs = none → Unique (x :: xs)

def Earlier (h : Pool) := Unique h ∧ ∀ i d, find (.localId i d) h = none

theorem empty_earlier : Earlier [] := ⟨.empty,fun _ _ => rfl⟩

theorem limits {x : Cell} {h : Pool} {i : SymbolId} (hit : find x h = some i) :
    firstFree ≤ i ∧ i < next h := by
  induction h with
  | nil => cases hit
  | cons y ys ih =>
    rw [find] at hit
    split at hit
    · cases hit
      exact ⟨Nat.le_add_right _ _,Nat.lt_succ_self _⟩
    · exact ⟨(ih hit).1,Nat.lt_succ_of_lt (ih hit).2⟩

theorem id_limits {i : SymbolId} {x : Cell} {h : Pool} (hit : atId i h = some x) :
    firstFree ≤ i ∧ i < next h := by
  induction h with
  | nil => cases hit
  | cons y ys ih =>
    rw [atId] at hit
    split at hit
    next equal =>
      cases equal;exact ⟨Nat.le_add_right _ _,Nat.lt_succ_self _⟩
    next => exact ⟨(ih hit).1,Nat.lt_succ_of_lt (ih hit).2⟩

theorem reread {x : Cell} {h : Pool} {i : SymbolId} (hit : find x h = some i) :
    atId i h = some x := by
  induction h with
  | nil => cases hit
  | cons y ys ih =>
    rw [find] at hit
    split at hit
    next same =>
      cases same;cases hit;rw [atId,ite_eq_left rfl]
    next =>
      rw [atId,ite_eq_right (Nat.ne_of_lt (limits hit).2)]
      exact ih hit

theorem recorded {h : Pool} {i : SymbolId} {x : Cell}
    (valid : Unique h) (hit : atId i h = some x) : find x h = some i := by
  induction valid with
  | empty => cases hit
  | add valid absent ih =>
    rw [atId] at hit
    split at hit
    next same =>
      cases same;cases hit;rw [find,ite_eq_left rfl]
    next =>
      have prior := ih hit
      rw [find]
      split
      next same => cases same;rw [absent] at prior;cases prior
      next => exact prior

theorem reverse_iff {h : Pool} (valid : Unique h) (key : Text) (i : SymbolId) :
    keyFor h i = some key ↔ find (.registered key) h = some i := by
  constructor
  · intro found
    obtain ⟨c,old,equal⟩ := Assign.bind_some_iff.mp found
    cases c <;> cases equal
    exact recorded valid old
  · intro found;rw [keyFor,reread found];rfl

theorem well_known_miss (h : Pool) (c : Constant) : keyFor h c.id = none := by
  rw [keyFor]
  cases state : atId c.id h with
  | none => rfl
  | some x => exact False.elim (Nat.not_lt_of_ge (id_limits state).1 (below c))

theorem reserved (x : Cell) (h : Pool) :
    find x (reserve x h).2 = some (reserve x h).1 := by
  rw [reserve]
  split
  next hit => exact hit
  next => exact ite_eq_left rfl

theorem stable (x : Cell) {h : Pool} {y : Cell} {i : SymbolId}
    (old : find y h = some i) : find y (reserve x h).2 = some i := by
  rw [reserve]
  split
  next => exact old
  next miss =>
    have diff : y ≠ x := by intro eq;cases eq;rw [miss] at old;cases old
    exact (ite_eq_right diff).trans old

theorem reserve_unique {h : Pool} (valid : Unique h) (x : Cell) :
    Unique (reserve x h).2 := by
  rw [reserve]
  split
  next => exact valid
  next miss => exact .add valid miss

theorem key_recovers (key : Text) (h : Pool) :
    keyFor (intern key h).2 (intern key h).1 = some key := by
  rw [intern,keyFor,reread (reserved (.registered key) h)]
  rfl

theorem intern_twice (key : Text) (h : Pool) :
    intern key (intern key h).2 = intern key h := by
  have old := reserved (.registered key) h
  change find (.registered key) (intern key h).2 = some (intern key h).1 at old
  change reserve (.registered key) (intern key h).2 = intern key h
  rw [reserve,old]

end JsProof.Test262.Symbols

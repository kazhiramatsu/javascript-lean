import ObjectBufferSlots
import ObjectArrayEditPlan

/-!
ECMA-262 2025 §§25.1.6.7 and 25.2.5.6. ArrayBuffer checks object identity and
re-reads its current byte length. SharedArrayBuffer checks backing block identity.
The byte relation is for disjoint stores with no competing agent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Slice
open JsProof.Values DataViews

structure Window where
  first : Nat
  count : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def interval (length : Nat) (start : Number) (stop : Option Number) : Window :=
  let first := ArrayEdit.relative length (ArraySearch.truncate start)
  let last := match stop with
    | none => length
    | some n => ArrayEdit.relative length (ArraySearch.truncate n)
  ⟨first,last-first⟩

theorem bounded (length : Nat) (start : Number) (stop : Option Number) :
    let w := interval length start stop
    w.first ≤ length ∧ w.count ≤ length-w.first := by
  dsimp only [interval]
  refine ⟨ArrayEdit.relative_le ..,?_⟩
  apply Nat.sub_le_sub_right
  cases stop with
  | none => exact Nat.le_refl _
  | some n => exact ArrayEdit.relative_le ..

theorem complete (n : Nat) : interval n .nan none = ⟨0,n⟩ := by
  have zero : ArrayEdit.relative n (ArraySearch.truncate .nan) = 0 :=
    Nat.min_eq_right (Nat.zero_le _)
  rw [interval,zero]
  rfl

inductive Error where
  | absent | wrongKind | detached | sameObject | sameData | short | detachedSource
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Decision where
  | refuse (why : Error)
  | ready (count : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Block where
  id : Nat
  data : Nat
  slots : Option Slots
  deriving Repr, DecidableEq, Lean.ToExpr

def active : Slots → Bool
  | .detached _ => false
  | _ => true

def startGate (shared : Bool) (b : Option Slots) : Option Error :=
  match b with
  | none => some .absent
  | some k =>
    if k.isShared != shared then some .wrongKind
    else if active k then none else some .detached

/-- The source remains the same object. Its byte length or detachment
state may have changed since the interval was chosen. -/
def post (shared : Bool) (w : Window) (src dst : Block) : Decision :=
  match dst.slots with
  | none => .refuse .absent
  | some b =>
    if b.isShared != shared then .refuse .wrongKind
    else if !(active b) then .refuse .detached
    else if shared && src.data == dst.data then .refuse .sameData
    else if !shared && src.id == dst.id then .refuse .sameObject
    else if b.size < w.count then .refuse .short
    else if shared then .ready w.count
    else match src.slots with
      | some (.array n _) => .ready (min w.count (n-w.first))
      | _ => .refuse .detachedSource

private theorem neq_beq {a b : Nat} (no : a ≠ b) : (a == b) = false := by
  cases same : a == b
  · rfl
  · exact False.elim (no (Nat.eq_of_beq_eq_true same))

theorem same_shared (w : Window) (i j data n : Nat) (m : Option Nat) (s : Option Slots) :
    post true w ⟨i,data,s⟩ ⟨j,data,some (.shared n m)⟩ = .refuse .sameData := by
  unfold post
  dsimp only
  rw [show (data == data) = true from Nat.beq_refl _]
  rfl

theorem same_unshared (w : Window) (id i j n : Nat) (m : Option Nat) (s : Option Slots) :
    post false w ⟨id,i,s⟩ ⟨id,j,some (.array n m)⟩ = .refuse .sameObject := by
  unfold post
  dsimp only
  rw [show (id == id) = true from Nat.beq_refl _]
  rfl

theorem shrunk {w : Window} {source dest old n : Nat} {s m : Option Nat}
    (different : source ≠ dest) (fits : w.count ≤ n) (i j : Nat) :
    post false w ⟨source,i,some (.array old s)⟩ ⟨dest,j,some (.array n m)⟩ =
      .ready (min w.count (old-w.first)) := by
  unfold post
  dsimp only
  have no : (source == dest) = false := neq_beq different
  rw [no]
  change (if n < w.count then Decision.refuse .short else _) = _
  exact ite_eq_right (Nat.not_lt_of_ge fits)

def copy (source target first count : Nat) (h : Bytes) : Bytes := fun id i =>
  if id = target ∧ i < count then h source (first+i) else h id i

structure Copied (source target first count : Nat) (h t : Bytes) : Prop where
  fresh : source ≠ target
  exact : ∀ i, i < count → t target i = h source (first+i)
  unchanged : ∀ id i, id ≠ target ∨ count ≤ i → t id i = h id i

theorem copied {source target : Nat} (fresh : source ≠ target) (first count : Nat) (h : Bytes) :
    Copied source target first count h (copy source target first count h) := by
  refine ⟨fresh,?_,?_⟩
  · intro i yes
    exact ite_eq_left ⟨rfl,yes⟩
  · intro id i rest
    apply ite_eq_right
    rintro ⟨eq,bound⟩
    cases rest with
    | inl no => exact no eq
    | inr no => exact Nat.not_lt_of_ge no bound

theorem Copied.unique {src dst first count h t u}
    (a : Copied src dst first count h t) (b : Copied src dst first count h u)
    (id i : Nat) : t id i = u id i := by
  by_cases test : id = dst ∧ i < count
  · obtain ⟨rfl,ok⟩ := test
    exact (a.exact i ok).trans (b.exact i ok).symm
  · have frame : id ≠ dst ∨ count ≤ i := by
      by_cases eq : id = dst
      · exact .inr (Nat.le_of_not_lt fun lt => test ⟨eq,lt⟩)
      · exact .inl eq
    exact (a.unchanged id i frame).trans (b.unchanged id i frame).symm

end JsProof.Objects.Buffers.Slice

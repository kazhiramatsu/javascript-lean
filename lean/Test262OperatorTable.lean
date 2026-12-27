import Test262NumberExponent
import Test262NumberText
import Test262GlobalNames

/-!
A projection of fresh Array objects to their own numeric properties
and length. Writes to absent indices on the standard prototype chain
always create an own data property. No aliasing, holes on a read or
observations of the final loop control variables are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OperatorTable
open Values

structure Table where
  length : Nat := 0
  entries : List (Nat × Number) := []

def atIndex (i : Nat) : List (Nat × Number) → Option Number
  | [] => none
  | (j,v)::tail => if i = j then some v else atIndex i tail

def Table.write (t : Table) (i : Nat) (v : Number) : Table :=
  ⟨max t.length (i+1),(i,v)::t.entries⟩

def Table.read (t : Table) (i : Nat) : Option Number :=
  if i < t.length then atIndex i t.entries else none

theorem written (t : Table) (i : Nat) (v : Number) :
    (t.write i v).read i = some v := by
  have lt := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_right t.length (i+1))
  rw [Table.read,Table.write]
  exact (ite_eq_left lt).trans (by rw [atIndex,ite_eq_left rfl])

theorem preserves (t : Table) (v : Number) {i j : Nat}
    (inBounds : j < t.length) (other : j ≠ i) :
    (t.write i v).read j = t.read j := by
  have le := Nat.lt_of_lt_of_le inBounds (Nat.le_max_left t.length (i+1))
  unfold Table.read
  rw [ite_eq_left inBounds,ite_eq_left (show j < (t.write i v).length from le)]
  exact ite_eq_right other

theorem length_after (t : Table) (i : Nat) (v : Number) :
    (t.write i v).length = if i < t.length then t.length else i + 1 := by
  change max t.length (i+1) = _
  split
  · next h => exact Nat.max_eq_left h
  · next h => exact Nat.max_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt h))

inductive Binding where
  | scalar (n : Number)
  | array (a : Table)

inductive Setup where
  | scalar (name : String) (n : Number)
  | array (name : String)
  | write (name : String) (index : Nat) (n : Number)
  deriving Lean.ToExpr

abbrev Store := List (String × Binding)
abbrev Counters := List (String × Nat)

def find {α : Type} (name : String) : List (String × α) → Option α
  | [] => none
  | (x,v)::more => if name = x then some v else find name more

def fresh (s : Store) (x : String) :=
  Realm.scriptIdentifier x && (find x s).isNone

def array (s : Store) (x : String) : Option Table := do
  let .array a ← find x s | none
  return a

-- Each binding is initialized once. The shadow entries represent
-- versions of the same array, with no reference equality operation.
def step (s : Store) : Setup → Option Store
  | .scalar x n => if fresh s x then some ((x,.scalar n)::s) else none
  | .array x => if fresh s x then some ((x,.array {})::s) else none
  | .write x i n => do
    guard (i < 64)
    let a ← array s x
    return (x,.array (a.write i n))::s

def setup : List Setup → Store → Option Store
  | [],s => some s
  | a::rest,s => (step s a).bind (setup rest)

inductive Initialized : List Setup → Store → Store → Prop where
  | done : Initialized [] s s
  | next (head : step s a = some t) (tail : Initialized rest t u) : Initialized (a::rest) s u

theorem setup_iff : setup p s = some u ↔ Initialized p s u := by
  constructor
  · induction p generalizing s with
    | nil => intro h; cases h; exact .done
    | cons a rest ih =>
      intro h
      rw [setup] at h
      cases e : step s a with
      | none => rw [e] at h; cases h
      | some t => rw [e] at h; exact .next e (ih h)
  · intro done
    induction done with
    | done => rfl
    | next head _ tail => rw [setup,head]; exact tail

inductive Limit where
  | length (name : String)
  | variable (name : String)
  deriving Lean.ToExpr

structure Loop where
  index : String
  source : Limit
  deriving Lean.ToExpr

def boundLength (n : Nat) : Option Nat :=
  if 0 < n ∧ n ≤ 64 then some n else none

theorem boundLength_iff : boundLength k = some n ↔ (0 < k ∧ k ≤ 64) ∧ k = n := by
  unfold boundLength
  split
  · next h => exact ⟨fun e => ⟨h,Option.some.inj e⟩,fun p => congrArg some p.2⟩
  · next h => exact ⟨(fun e => by cases e),fun p => False.elim (h p.1)⟩

-- A separately initialized bound may differ from every table length.
-- Read it on its own merits. Reject fractions instead of truncating.
def count (n : Number) : Option Nat := do
  let some (false,u) := n.finiteUnits | none
  let k := u / 2^1074
  if n = Number.ofNat k then some k else none

theorem count_exact {x : Number} (ok : count x = some n) : x = Number.ofNat n := by
  unfold count at ok
  cases e : x.finiteUnits with
  | none => rw [e] at ok; cases ok
  | some p =>
    obtain ⟨b,u⟩ := p
    cases b
    · rw [e] at ok
      change (if x = Number.ofNat (u / 2^1074) then some (u / 2^1074) else none) = some n at ok
      split at ok
      next eq => cases ok; exact eq
      · cases ok
    · rw [e] at ok; cases ok

def Limit.read (s : Store) : Limit → Option Nat
  | .length name => (array s name).map Table.length
  | .variable name => do
    let .scalar n ← find name s | none
    count n

theorem Limit.scalar_exact {name : String} (ok : Limit.read s (.variable name) = some k) :
    find name s = some (.scalar (.ofNat k)) := by
  rw [Limit.read] at ok
  cases e : find name s with
  | none => rw [e] at ok; cases ok
  | some b =>
    rw [e] at ok
    cases b with
    | array => cases ok
    | scalar x =>
      rw [count_exact (show count x = some k from ok)]

def Loop.bound (loop : Loop) (s : Store) (c : Counters) : Option Nat := do
  guard (fresh s loop.index && (find loop.index c).isNone)
  boundLength (← loop.source.read s)

theorem Loop.size {loop : Loop} (bound : loop.bound s c = some n) : 0 < n ∧ n ≤ 64 := by
  unfold Loop.bound at bound
  cases f : fresh s loop.index && (find loop.index c).isNone <;> rw [f] at bound
  · cases bound
  cases a : loop.source.read s <;> rw [a] at bound
  · cases bound
  next t =>
    obtain ⟨size,rfl⟩ := boundLength_iff.mp
      (show boundLength t = some n from bound)
    exact size

theorem Loop.counter {loop : Loop} (bound : loop.bound s c = some n) (active : i < n) :
    (Number.ofNat i).lt (.ofNat n) = true ∧
    (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) ∧
    (Number.ofNat n).lt (.ofNat n) = false := by
  have small := Nat.le_trans (size bound).2 (by decide : 64 ≤ 2^53)
  have next := Nat.le_trans active small
  rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt active) small) small,
    decide_eq_true active]
  exact ⟨rfl,Number.natural_exact next,Number.lt_irrefl _⟩

end JsProof.Test262.OperatorTable

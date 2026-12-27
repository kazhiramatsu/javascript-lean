import ObjectArrayEdit

/-! ECMA-262 (2025) §§23.1.3.1, 4, 7, 26, 33, 35 and 39.
Keep omitted arguments, relative offsets, target positions and lengths
separate. No list of indices is materialized before the budget check. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayRange

inductive Method where
  | atIndex | copyWithin | fill | reverse | toReversed | toSpliced | withIndex
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  method : Method
  receiver : Value
  args : List Value
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Offset := ArraySearch.Offset

def index (n : Nat) : Offset → Option Nat
  | .natural j => if j < n then some j else none
  | .negative j => if j < n then some (n-(j+1)) else none
  | _ => none

theorem index_natural (n j k : Nat) :
    index n (.natural j) = some k ↔ j < n ∧ j = k := by
  rw [index]
  split
  · next lt => exact ⟨fun eq => ⟨lt,Option.some.inj eq⟩,fun h => congrArg some h.2⟩
  · next no => exact ⟨fun e => (by cases e),fun h => (no h.1).elim⟩

theorem index_negative (n j k : Nat) :
    index n (.negative j) = some k ↔ j < n ∧ n-(j+1) = k := by
  rw [index]
  split
  · next lt => exact ⟨fun eq => ⟨lt,Option.some.inj eq⟩,fun h => congrArg some h.2⟩
  · next no => exact ⟨fun e => (by cases e),fun h => (no h.1).elim⟩

theorem index_lt {n k : Nat} {x : Offset} (valid : index n x = some k) : k < n := by
  cases x with
  | natural j =>
    obtain ⟨lt,rfl⟩ := (index_natural _ _ _).mp valid
    exact lt
  | negative j =>
    obtain ⟨lt,rfl⟩ := (index_negative _ _ _).mp valid
    exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le j) lt) (Nat.zero_lt_succ j)
  | _ => cases valid

structure Copy where
  source : Nat
  target : Nat
  count : Nat
  deriving Repr, DecidableEq

def Copy.make (size target start finish : Nat) : Copy :=
  ⟨start,target,min (finish-start) (size-target)⟩

def Copy.backward (c : Copy) := decide (c.source < c.target ∧ c.target < c.source+c.count)

def Copy.order (c : Copy) :=
  if c.backward then (List.range c.count).reverse else List.range c.count

theorem Copy.descending {c : Copy} (lower : c.source < c.target)
    (overlap : c.target < c.source+c.count) : c.order = (List.range c.count).reverse :=
  ite_eq_left (decide_eq_true ⟨lower,overlap⟩)

theorem Copy.ascending {c : Copy} (forward : c.target ≤ c.source ∨ c.source+c.count ≤ c.target) :
    c.order = List.range c.count := by
  apply ite_eq_right
  intro rev
  obtain ⟨lower,overlap⟩ := of_decide_eq_true rev
  exact forward.elim (fun le => Nat.not_lt_of_ge le lower)
    (fun le => Nat.not_lt_of_ge le overlap)

theorem Copy.bounds {n start stop target j : Nat}
    (small : j < (Copy.make n target start stop).count) :
    j < stop-start ∧ j < n-target :=
  ⟨Nat.lt_of_lt_of_le small (Nat.min_le_left _ _),Nat.lt_of_lt_of_le small (Nat.min_le_right _ _)⟩

theorem Copy.order_size (c : Copy) : c.order.length = c.count := by
  unfold Copy.order
  split <;> simp only [List.length_reverse,List.length_range]

-- A dense action reads even an absent property. An existing data value
-- of undefined and a hole therefore both create an own undefined result.
inductive Action where
  | edit (a : ArrayEdit.Action)
  | exchange (id lo hi : Nat)
  | dense (source target fromIndex toIndex : Nat)
  | create (target index : Nat) (value : Value)
  deriving Repr, DecidableEq

def reads (source target fromIndex toIndex n : Nat) : List Action :=
  (List.range n).map (fun j => .dense source target (fromIndex+j) (toIndex+j))

def createMany (target start : Nat) : List Value → List Action
  | [] => []
  | x :: xs => .create target start x :: createMany target (start+1) xs

inductive Plan where
  | done (answer : Value)
  | copy (id : ObjectId) (window : Copy)
  | fill (id : ObjectId) (start n : Nat) (value : Value)
  | reverse (id : ObjectId) (size : Nat)
  | reversed (source target : ObjectId) (size : Nat)
  | spliced (edit : ArrayEdit.Plan)
  | replaced (source target : ObjectId) (size k : Nat) (value : Value)
  deriving Repr, DecidableEq

def Plan.answer : Plan → Value
  | .done v => v
  | .copy id _ | .fill id .. | .reverse id .. => .object id
  | .reversed _ target _ | .replaced _ target .. => .object target
  | .spliced p => .object p.target

def Plan.script : Plan → List Action
  | .done _ => []
  | .copy id c =>
    c.order.map fun j => .edit (.move id (c.source+j) (c.target+j))
  | .fill id start n value =>
    (List.range n).map fun j => .edit (.put id (start+j) value)
  | .reverse id size =>
    (List.range (size / 2)).map fun j => .exchange id j (size-1-j)
  | .reversed i target size =>
    (List.range size).map fun j => .dense i target (size-1-j) j
  | .spliced p =>
    reads p.source p.target 0 0 p.start ++ createMany p.target p.start p.items ++
      reads p.source p.target (p.start+p.count) (p.start+p.items.length) p.tail
  | .replaced i target size k v =>
    reads i target 0 0 k ++ .create target k v :: reads i target (k+1) (k+1) (size-(k+1))

def Plan.work : Plan → Nat
  | .done _ => 0
  | .copy _ c => c.count
  | .fill _ _ n _ => n
  | .reverse _ size => size / 2
  | .reversed _ _ size => size
  | .spliced p => p.start+p.items.length+p.tail
  | .replaced _ _ size k _ => k+((size-(k+1))+1)

theorem created_count (id k : Nat) (xs : List Value) :
    (createMany id k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => rw [createMany,List.length_cons,ih]; rfl

theorem work_exact (p : Plan) : p.script.length = p.work := by
  cases p <;> simp only [Plan.script,Plan.work,List.length_nil,List.length_cons,List.length_map,
    List.length_range,List.length_append,Copy.order_size,reads,created_count]

end JsProof.Objects.ArrayRange

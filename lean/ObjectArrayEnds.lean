import ObjectArrayEditTrace

/-! ECMA-262 (2025) §§23.1.3.22–23, 23.1.3.27 and 23.1.3.37.
Push, pop, shift and unshift share the mutation part of splice.
They never allocate a result array. A nonempty pop or shift reads the
endpoint directly, before any moves or deletes. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayEnds

inductive Method where
  | push | pop | shift | unshift
  deriving Repr, DecidableEq, Lean.ToExpr

structure Plan where
  edit : ArrayEdit.Plan
  answer : Value
  deriving Repr, DecidableEq

def Plan.script (p : Plan) := p.edit.changes

def Plan.work (p : Plan) := p.edit.work - p.edit.count - 1

theorem work_exact (p : Plan) : p.script.length = p.work := by
  unfold Plan.script Plan.work
  rw [← ArrayEdit.work_exact,ArrayEdit.Plan.script,List.length_append,
    ArrayEdit.Plan.copies,List.length_map,List.length_range,List.length_cons,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel]

def insert (i n atIndex : Nat) (items : List Value) : Plan :=
  ⟨⟨.splice,i,i,n,atIndex,0,items⟩,ArrayCallback.indexValue (n+items.length)⟩

def remove (i n atIndex : Nat) (v : Value) : Plan :=
  ⟨⟨.splice,i,i,n+1,atIndex,1,[]⟩,v⟩

def empty (i : ObjectId) : Plan := ⟨⟨.splice,i,i,0,0,0,[]⟩,.undef⟩

variable {S : Type}

def add (h : Heap S) (i n atIndex : Nat) (items : List Value) : Option (Outcome S Plan) :=
  if n+items.length > ArraySearch.limit then some (.typeError,h)
  else some (.normal (insert i n atIndex items),h)

def take (ops : ArrayEdit.Ops S) (h : Heap S) (i n atIndex : Nat) :
    Option (Outcome S Plan) :=
  (ops.base.get h i (Assign.indexKey atIndex)).map (Outcome.map (remove i n atIndex))

def choose (ops : ArrayEdit.Ops S) (h : Heap S) (i : ObjectId) (args : List Value) :
    Method → Nat → Option (Outcome S Plan)
  | .push,n => add h i n n args
  | .unshift,n => add h i n 0 args
  | .pop,0 | .shift,0 => some (.normal (empty i),h)
  | .pop,n+1 => take ops h i n n
  | .shift,n+1 => take ops h i n 0

def prepare (ops : ArrayEdit.Ops S) (h : Heap S) (m : Method) (receiver : Value)
    (args : List Value) : Option (Outcome S Plan) :=
  (ArraySearch.toObject ops.base h receiver).bind fun boxed =>
    Outcome.bind boxed fun i t =>
      (ArrayEdit.measure ops t i).bind fun size =>
        Outcome.bind size fun n u => choose ops u i args m (ArraySearch.toLength n)

variable {ops : ArrayEdit.Ops S} {h t u : Heap S} {m : Method}
  {i n atIndex : Nat} {v : Value} {args : List Value}

theorem captured {size : ArraySearch.Offset}
    (boxed : ArraySearch.toObject ops.base h v = some (.normal i,t))
    (measured : ArrayEdit.measure ops t i = some (.normal size,u)) :
    prepare ops h m v args = choose ops u i args m (ArraySearch.toLength size) := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [measured]

theorem overflow (large : n+args.length > ArraySearch.limit) :
    add h i n atIndex args = some (.typeError,h) := ite_eq_left large

theorem permitted (fits : n+args.length ≤ ArraySearch.limit) :
    add h i n atIndex args = some (.normal (insert i n atIndex args),h) :=
  ite_eq_right (Nat.not_lt.mpr fits)

theorem read_value (read : ops.base.get h i (Assign.indexKey atIndex) = some (.normal v,t)) :
    take ops h i n atIndex = some (.normal (remove i n atIndex v),t) := by
  rw [take,read]
  rfl

theorem read_failure (read : ops.base.get h i (Assign.indexKey atIndex) = some (.throwValue v,t)) :
    take ops h i n atIndex = some (.throwValue v,t) := by rw [take,read]; rfl

theorem empty_writes : (empty i).script = [.resize i 0] ∧ (empty i).answer = .undef :=
  ⟨rfl,rfl⟩

theorem push (i n : Nat) (items : List Value) :
    (insert i n n items).script =
      ArrayEdit.placements i n items ++ [.resize i (n + items.length)] := by
  unfold Plan.script insert
  rw [ArrayEdit.Plan.changes]
  have moves : (ArrayEdit.Plan.mk .splice i i n n 0 items).moves = [] := by
    rw [ArrayEdit.Plan.moves]
    split
    · rfl
    · dsimp only [ArrayEdit.Plan.tail]
      rw [Nat.sub_self]
      split <;> rfl
  dsimp only
  rw [moves,ArrayEdit.Plan.deletions]
  dsimp only
  rw [Nat.zero_sub]
  rfl

theorem unshift_empty (i n : Nat) : (insert i n 0 []).script = [.resize i n] := rfl

private theorem mapping {f g : Nat → ArrayEdit.Action} (indices : List Nat)
    (same : ∀ j, f j = g j) : indices.map f = indices.map g := by
  induction indices with
  | nil => rfl
  | cons i is ih => rw [List.map_cons,List.map_cons,same,ih]

theorem unshift_nonempty (i n : Nat) (x : Value) (xs : List Value) :
    (insert i n 0 (x :: xs)).script =
      (List.range n).reverse.map (fun j => ArrayEdit.Action.move i j ((x :: xs).length+j)) ++
        ArrayEdit.placements i 0 (x :: xs) ++ [.resize i (n+(x :: xs).length)] := by
  let p := (insert i n 0 (x :: xs)).edit
  obtain ⟨move,erase⟩ := ArrayEdit.grow p (Nat.zero_lt_succ xs.length)
  change p.changes = _
  rw [ArrayEdit.Plan.changes]
  change p.moves ++ p.deletions ++ _ ++ _ = _
  rw [move,erase,List.append_nil]
  have movement : (List.range p.tail).reverse.map p.movement =
      (List.range p.tail).reverse.map (fun j => ArrayEdit.Action.move i j ((x :: xs).length + j)) := by
    apply mapping
    intro j
    change ArrayEdit.Action.move i (0+0+j) (0+(x :: xs).length+j) = _
    rw [Nat.zero_add,Nat.zero_add]
  rw [movement]
  rfl

theorem pop (i n : Nat) (v : Value) :
    (remove i n n v).script = [.erase i n,.resize i n] := by
  unfold Plan.script remove
  dsimp only [ArrayEdit.Plan.changes,ArrayEdit.Plan.moves,ArrayEdit.Plan.tail]
  rw [Nat.add_sub_cancel_left]
  rfl

theorem shift (i n : Nat) (v : Value) :
    (remove i n 0 v).script =
      (List.range n).map (fun j => ArrayEdit.Action.move i (1+j) j) ++
        [.erase i n,.resize i n] := by
  let p := (remove i n 0 v).edit
  have move := ArrayEdit.shrink p (Nat.zero_lt_succ 0)
  change p.changes = _
  rw [ArrayEdit.Plan.changes]
  change p.moves ++ p.deletions ++ _ ++ _ = _
  rw [move]
  have movement : (List.range p.tail).map p.movement =
      (List.range p.tail).map (fun j => ArrayEdit.Action.move i (1+j) j) := by
    apply mapping
    intro j
    change ArrayEdit.Action.move i (1+j) (0+j) = _
    rw [Nat.zero_add]
  rw [movement]
  change _ ++ [ArrayEdit.Action.erase i n] ++ [] ++ _ = _
  rw [List.append_nil,List.append_assoc]
  rfl

end JsProof.Objects.ArrayEnds

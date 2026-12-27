import ObjectArraySortDecorate

/-! ECMA-262 (2025) §§23.1.3.30 and 23.1.3.34. The comparator check
precedes boxing and the length read. The copying operation allocates a
plain Array before the first indexed read. Each method has its own hole
policy. An absent result of comparison is a refusal, while a successful
check returning none means a non-callable argument. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySort

inductive Method where
  | sort | toSorted
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  method : Method
  receiver : Value
  comparator : Value := .undef
  deriving Repr, DecidableEq, Lean.ToExpr

structure Ops (S : Type) where
  range : ArrayRange.Ops S
  comparison : Heap S → Value → Option (Option Keyer)

structure Plan where
  method : Method
  source : ObjectId
  target : ObjectId
  length : Nat
  key : Keyer

variable {S : Type}

def allocate (ops : Ops S) (h : Heap S) (i n : Nat) (key : Keyer) :
    Method → Option (Outcome S Plan)
  | .sort => some (.normal ⟨.sort,i,i,n,key⟩,h)
  | .toSorted => (ops.range.fresh h n).map
      (Outcome.map fun j => ⟨.toSorted,i,j,n,key⟩)

def prepare (ops : Ops S) (h : Heap S) (r : Request) : Option (Outcome S Plan) := do
  match ← ops.comparison h r.comparator with
  | none => return (.typeError,h)
  | some key =>
    let boxed ← ArraySearch.toObject ops.range.edit.base h r.receiver
    Outcome.bind boxed fun i t => do
      let size ← ArrayEdit.measure ops.range.edit t i
      Outcome.bind size fun len u => allocate ops u i (ArraySearch.toLength len) key r.method

def advance (ops : Ops S) (p : Plan) (h : Heap S) (k : Nat) (acc : List Value) :
    Option (Outcome S (List Value)) :=
  match p.method with
  | .sort => (ArrayEdit.probe ops.range.edit h p.source k).map
      (Outcome.map fun slot => match slot with
        | none => acc
        | some v => acc ++ [v])
  | .toSorted => (ops.range.edit.base.get h p.source (Assign.indexKey k)).map
      (Outcome.map fun v => acc ++ [v])

variable {ops : Ops S} {h t u : Heap S} {r : Request} {key : Keyer} {i n k : Nat}
  {len : ArraySearch.Offset} {p : Plan} {v e : Value} {acc : List Value}

theorem not_callable (invalid : ops.comparison h r.comparator = some none) :
    prepare ops h r = some (.typeError,h) := by rw [prepare,invalid]; rfl

theorem captured (valid : ops.comparison h r.comparator = some (some key))
    (box : ArraySearch.toObject ops.range.edit.base h r.receiver = some (.normal i,t))
    (size : ArrayEdit.measure ops.range.edit t i = some (.normal len,u)) :
    prepare ops h r = allocate ops u i (ArraySearch.toLength len) key r.method := by
  rw [prepare,valid]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [box]
  dsimp only [Option.bind,Outcome.bind]
  rw [size]

theorem same_receiver :
    allocate ops h i n key .sort = some (.normal ⟨.sort,i,i,n,key⟩,h) := rfl

theorem creation_throws (error : ops.range.fresh h n = some (.throwValue e,t)) :
    allocate ops h i n key .toSorted = some (.throwValue e,t) := by
  rw [allocate,error]; rfl

theorem skips_hole (mode : p.method = .sort)
    (absent : ops.range.edit.base.has h p.source (Assign.indexKey k) = some (.normal false,t)) :
    advance ops p h k acc = some (.normal acc,t) := by
  rw [advance,mode]
  dsimp only
  rw [ArrayEdit.absent absent]
  rfl

theorem reads_present (mode : p.method = .sort)
    (yes : ops.range.edit.base.has h p.source (Assign.indexKey k) = some (.normal true,t))
    (read : ops.range.edit.base.get t p.source (Assign.indexKey k) = some (.normal v,u)) :
    advance ops p h k acc = some (.normal (acc ++ [v]),u) := by
  rw [advance,mode]
  dsimp only
  rw [ArrayEdit.present yes read]
  rfl

theorem reads_through_holes (mode : p.method = .toSorted)
    (read : ops.range.edit.base.get h p.source (Assign.indexKey k) = some (.normal v,t)) :
    advance ops p h k acc = some (.normal (acc ++ [v]),t) := by
  rw [advance,mode]
  dsimp only
  rw [read]
  rfl

end JsProof.Objects.ArraySort

import ObjectArrayRangePlan

/-! Length capture, argument conversions and result creation are
separate transitions. Fresh creation for the copying methods takes
only a requested size, with no species or constructor lookup. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayRange

structure Ops (S : Type) where
  edit : ArrayEdit.Ops S
  fresh : Heap S → Nat → Option (Outcome S ObjectId)
  rangeError : Heap S → Value × Heap S

variable {S : Type}

def arg (xs : List Value) (i : Nat) : Value := (xs.drop i).head?.getD .undef

def endpoint (ops : Ops S) (h : Heap S) (n : Nat) (stop : Value) :
    Option (Outcome S Nat) :=
  match stop with
  | .primitive .undef => some (.normal n,h)
  | v => (ops.edit.base.convert h v).map (Outcome.map (ArrayEdit.relative n))

def interval (ops : Ops S) (h : Heap S) (n : Nat) (a b : Value)
    (make : Nat → Nat → Plan) : Option (Outcome S Plan) :=
  (ops.edit.base.convert h a).bind fun first =>
    Outcome.bind first fun start t =>
      (endpoint ops t n b).map (Outcome.map (make (ArrayEdit.relative n start)))

def atPosition (ops : Ops S) (h : Heap S) (i n : Nat) (x : Offset) :
    Option (Outcome S Plan) :=
  match index n x with
  | none => some (.normal (.done .undef),h)
  | some j => (ops.edit.base.get h i (Assign.indexKey j)).map (Outcome.map Plan.done)

def replace (ops : Ops S) (h : Heap S) (i n : Nat) (x : Offset) (v : Value) :
    Option (Outcome S Plan) :=
  match index n x with
  | none =>
    let (error,t) := ops.rangeError h
    some (.throwValue error,t)
  | some k => (ops.fresh h n).map (Outcome.map fun target => .replaced i target n k v)

def spliceTarget (ops : Ops S) (h : Heap S) (r : ArrayEdit.Request) (i n : Nat)
    (first second : Offset) : Option (Outcome S Plan) :=
  let count := r.count n (ArrayEdit.relative n first) second
  let size := n-count+r.items.length
  if size > ArraySearch.limit then some (.typeError,h)
  else (ops.fresh h size).map (Outcome.map fun target => .spliced (r.plan i target n first second))

def splice (ops : Ops S) (h : Heap S) (i n : Nat) (r : ArrayEdit.Request) :
    Option (Outcome S Plan) :=
  (ops.edit.base.convert h r.start).bind fun first =>
    Outcome.bind first fun k t =>
      (ArrayEdit.remaining ops.edit t r).bind fun second =>
        Outcome.bind second fun count u => spliceTarget ops u r i n k count

def choose (ops : Ops S) (h : Heap S) (i n : Nat) (r : Request) : Option (Outcome S Plan) :=
  match r.method with
  | .atIndex =>
    (ops.edit.base.convert h (arg r.args 0)).bind fun position =>
      Outcome.bind position fun x t => atPosition ops t i n x
  | .withIndex =>
    (ops.edit.base.convert h (arg r.args 0)).bind fun position =>
      Outcome.bind position fun x t => replace ops t i n x (arg r.args 1)
  | .copyWithin =>
    (ops.edit.base.convert h (arg r.args 0)).bind fun target =>
      Outcome.bind target fun off t =>
        interval ops t n (arg r.args 1) (arg r.args 2) fun start stop =>
          .copy i (Copy.make n (ArrayEdit.relative n off) start stop)
  | .fill =>
    interval ops h n (arg r.args 1) (arg r.args 2) fun start stop =>
      .fill i start (stop-start) (arg r.args 0)
  | .reverse => some (.normal (.reverse i n),h)
  | .toReversed => (ops.fresh h n).map (Outcome.map fun target => .reversed i target n)
  | .toSpliced => splice ops h i n ⟨.splice,r.receiver,r.args⟩

def prepare (ops : Ops S) (h : Heap S) (r : Request) : Option (Outcome S Plan) :=
  (ArraySearch.toObject ops.edit.base h r.receiver).bind fun boxed =>
    Outcome.bind boxed fun i t =>
      (ArrayEdit.measure ops.edit t i).bind fun size =>
        Outcome.bind size fun len u => choose ops u i (ArraySearch.toLength len) r

variable {ops : Ops S} {h t u : Heap S} {r : Request} {i n j target : Nat}
  {x y : Offset} {v e : Value}

theorem captured (box : ArraySearch.toObject ops.edit.base h r.receiver = some (.normal i,t))
    (size : ArrayEdit.measure ops.edit t i = some (.normal x,u)) :
    prepare ops h r = choose ops u i (ArraySearch.toLength x) r := by
  rw [prepare,box]
  dsimp only [Option.bind,Outcome.bind]
  rw [size]

theorem length_abrupt (box : ArraySearch.toObject ops.edit.base h r.receiver = some (.normal i,t))
    (size : ArrayEdit.measure ops.edit t i = some (.throwValue e,u)) :
    prepare ops h r = some (.throwValue e,u) := by
  rw [prepare,box]
  dsimp only [Option.bind,Outcome.bind]
  rw [size]

theorem outside (miss : index n x = none) (error : ops.rangeError h = (e,t)) :
    atPosition ops h i n x = some (.normal (.done .undef),h) ∧
    replace ops h i n x v = some (.throwValue e,t) := by
  rw [atPosition,replace,miss]
  refine ⟨rfl,?_⟩
  change some (Completion.throwValue (ops.rangeError h).1,(ops.rangeError h).2) = _
  rw [error]

theorem read (hit : index n x = some j)
    (got : ops.edit.base.get h i (Assign.indexKey j) = some (.normal v,t)) :
    atPosition ops h i n x = some (.normal (.done v),t) := by
  rw [atPosition,hit]
  change (ops.edit.base.get h i (Assign.indexKey j)).map (Outcome.map Plan.done) = _
  rw [got]
  rfl

theorem replaced (hit : index n x = some j) (made : ops.fresh h n = some (.normal target,t)) :
    replace ops h i n x v = some (.normal (.replaced i target n j v),t) := by
  rw [replace,hit,made]
  rfl

theorem start_before_end {a b : Value} {make : Nat → Nat → Plan}
    (start : ops.edit.base.convert h a = some (.normal x,t))
    (last : endpoint ops t n b = some (.normal j,u)) :
    interval ops h n a b make = some (.normal (make (ArrayEdit.relative n x) j),u) := by
  rw [interval,start]
  dsimp only [Option.bind,Outcome.bind]
  rw [last]
  rfl

theorem start_throws {a b : Value} {make : Nat → Nat → Plan}
    (start : ops.edit.base.convert h a = some (.throwValue e,t)) :
    interval ops h n a b make = some (.throwValue e,t) := by rw [interval,start]; rfl

theorem target_throws {a : Value} {xs : List Value}
    (failed : ops.edit.base.convert h (arg xs 0) = some (.throwValue e,t)) :
    choose ops h i n ⟨.copyWithin,a,xs⟩ = some (.throwValue e,t) := by
  rw [choose]
  dsimp only
  rw [failed]
  rfl

theorem overflow {q : ArrayEdit.Request}
    (tooMany : ArraySearch.limit < n-q.count n (ArrayEdit.relative n x) y+q.items.length) :
    spliceTarget ops h q i n x y = some (.typeError,h) := ite_eq_left tooMany

theorem allocated {q : ArrayEdit.Request}
    (small : n-q.count n (ArrayEdit.relative n x) y+q.items.length ≤ ArraySearch.limit)
    (made : ops.fresh h (n-q.count n (ArrayEdit.relative n x) y+q.items.length) =
      some (.normal target,t)) :
    spliceTarget ops h q i n x y = some (.normal (.spliced (q.plan i target n x y)),t) := by
  unfold spliceTarget
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr small),made]
  rfl

end JsProof.Objects.ArrayRange

import ObjectArraySearch

/-! ECMA-262 (2025) §23.1.3. Shared preparation for the array callback
methods. Length is captured before checking callability. Only map and
filter invoke ArraySpeciesCreate. Operations can fail abruptly and retain
effects. Missing support is represented by the outer Option. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayCallback
open Values

inductive Method where
  | every | someOf | forEach
  | find | findIndex | findLast | findLastIndex
  | map | filter | reduce | reduceRight
  deriving DecidableEq, Repr, Lean.ToExpr

def Method.descending : Method → Bool
  | .findLast | .findLastIndex | .reduceRight => true
  | _ => false

def Method.folds : Method → Bool
  | .reduce | .reduceRight => true
  | _ => false

def Method.probe : Method → ArraySearch.Method
  | .find | .findIndex | .findLast | .findLastIndex => .includes
  | _ => .indexOf

def Method.allocation (length : Nat) : Method → Option Nat
  | .map => some length
  | .filter => some 0
  | _ => none

def Method.window (method : Method) (len : Nat) : ArraySearch.Window :=
  ⟨len,0,method.descending⟩

def truth : Value → Bool
  | .primitive d => d.truth
  | _ => true

def indexValue (n : Nat) : Value := .primitive (.number (.ofNat n))

def boolean (b : Bool) : Value := .primitive (.flag b)

structure Request where
  method : Method
  receiver : Value
  callback : Value
  extra : Option Value := none
  deriving DecidableEq, Repr, Lean.ToExpr

structure Invocation where
  callback : Value
  thisArg : Value
  args : List Value
  deriving DecidableEq, Repr, Lean.ToExpr

structure Ops (S : Type) where
  base : ArraySearch.Ops S
  callable : Heap S → Value → Bool
  invoke : Heap S → Invocation → Option (Outcome S Value)
  allocate : Heap S → ObjectId → Nat → Option (Outcome S ObjectId)
  create : Heap S → ObjectId → Nat → Value → Option (Outcome S Unit)

structure Progress where
  accumulator : Option Value := none
  outputIndex : Nat := 0
  deriving DecidableEq, Repr

structure Loop (S : Type) where
  ops : Ops S
  request : Request
  receiver : ObjectId
  length : Nat
  target : Option ObjectId

variable {S : Type}

def Loop.method (q : Loop S) := q.request.method
def Loop.window (q : Loop S) := q.method.window q.length
def Loop.begin (q : Loop S) : Progress :=
  {accumulator := if q.method.folds then q.request.extra else none}

def Loop.finish (q : Loop S) (p : Progress) : Completion Value :=
  match q.method with
  | .reduce | .reduceRight =>
    match p.accumulator with
    | none => .typeError
    | some v => .normal v
  | .map | .filter =>
    match q.target with
    | none => .typeError
    | some i => .normal (.object i)
  | .every => .normal (boolean true)
  | .someOf => .normal (boolean false)
  | .findIndex | .findLastIndex => .normal (.primitive (.number (.ofInt (-1))))
  | _ => .normal .undef

def ready (ops : Ops S) (r : Request) (i length : Nat) (h : Heap S) :
    Option (Outcome S (Loop S)) :=
  if ops.callable h r.callback then
    match r.method.allocation length with
    | none => some (.normal ⟨ops,r,i,length,none⟩,h)
    | some n => (ops.allocate h i n).map
        (Outcome.map fun target => ⟨ops,r,i,length,some target⟩)
  else some (.typeError,h)

def prepare (ops : Ops S) (h : Heap S) (r : Request) : Option (Outcome S (Loop S)) :=
  (ArraySearch.toObject ops.base h r.receiver).bind fun boxed =>
    Outcome.bind boxed fun i t =>
      (ops.base.get t i Assign.lengthKey).bind fun length =>
        Outcome.bind length fun value next =>
          (ops.base.convert next value).bind fun measured =>
            Outcome.bind measured fun n final => ready ops r i (ArraySearch.toLength n) final

variable {ops : Ops S} {h t u v : Heap S} {r : Request} {i len : Nat}
  {size : Value} {n : ArraySearch.Offset}

theorem captured (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (found : ops.base.get t i Assign.lengthKey = some (.normal size,u))
    (converted : ops.base.convert u size = some (.normal n,v)) :
    prepare ops h r = ready ops r i (ArraySearch.toLength n) v := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [found]
  dsimp only [Option.bind,Outcome.bind]
  rw [converted]

theorem length_before_callback {e : Value}
    (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (failed : ops.base.get t i Assign.lengthKey = some (.throwValue e,u)) :
    prepare ops h r = some (.throwValue e,u) := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [failed]

theorem invalid_callback (bad : ops.callable h r.callback = false) :
    ready ops r i len h = some (.typeError,h) := by rw [ready,bad]; rfl

theorem no_allocation (callable : ops.callable h r.callback = true)
    (plain : r.method.allocation len = none) :
    ready ops r i len h = some (.normal ⟨ops,r,i,len,none⟩,h) := by
  rw [ready,ite_eq_left callable,plain]

theorem species {count target : Nat} (callable : ops.callable h r.callback = true)
    (makes : r.method.allocation len = some count)
    (created : ops.allocate h i count = some (.normal target,t)) :
    ready ops r i len h = some (.normal ⟨ops,r,i,len,some target⟩,t) := by
  rw [ready,ite_eq_left callable,makes]
  dsimp only
  rw [created]
  rfl

theorem allocated_lengths (n : Nat) :
    Method.map.allocation n = some n ∧ Method.filter.allocation n = some 0 := ⟨rfl,rfl⟩

theorem fold_empty {q : Loop S} (fold : q.method.folds = true) :
    q.finish q.begin =
      match q.request.extra with
      | some v => .normal v
      | none => .typeError := by
  rw [Loop.finish,Loop.begin,ite_eq_left fold]
  cases m : q.method <;> rw [m] at fold <;> cases fold <;> cases q.request.extra <;> rfl

end JsProof.Objects.ArrayCallback

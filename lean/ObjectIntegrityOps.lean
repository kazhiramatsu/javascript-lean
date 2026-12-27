import ObjectIntegrityWalk

/-! Effectful SetIntegrityLevel and TestIntegrityLevel in ECMA-262 (2025)
§§7.3.15–16. Each method consumes the heap left by the previous one.
Seal does not read a descriptor before defining each property. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

open Properties

/-- The internal methods may run user code. None means that this heap
model has no rule for the operation, distinct from a JS exception. -/
structure Ops (S : Type) where
  prevent : Heap S → ObjectId → Option (Outcome S Bool)
  extensible : Heap S → ObjectId → Option (Outcome S Bool)
  keys : Heap S → ObjectId → Option (Outcome S (List Key))
  own : Heap S → ObjectId → Key → Option (Outcome S (Option Descriptor))
  define : Heap S → ObjectId → Key → Fields → Option (Outcome S Bool)

inductive Task where
  | set (level : Level)
  | check (level : Level)
  deriving Repr, DecidableEq, Lean.ToExpr

variable {S : Type}

def after {A B : Type} (first : Option (Outcome S A))
    (next : A → Heap S → Option (Outcome S B)) : Option (Outcome S B) :=
  first.bind fun result => result.bind next

def beginTask (ops : Ops S) (h : Heap S) (i : ObjectId) : Task → Option (Outcome S Bool)
  | .set _ => ops.prevent h i
  | .check _ => (ops.extensible h i).map (Outcome.map Bool.not)

def changeKey (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) (fields : Fields) :=
  after (ops.define h i k fields) fun ok t =>
    if ok then some (.normal true,t) else some (.typeError,t)

def visit (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) : Task → Option (Outcome S Bool)
  | .set .sealed => changeKey ops h i k fixed
  | .set .frozen =>
    after (ops.own h i k) fun found t =>
      match found with
      | none => some (.normal true,t)
      | some d => changeKey ops t i k (patch .frozen d)
  | .check level =>
    after (ops.own h i k) fun found t =>
      match found with
      | none => some (.normal true,t)
      | some d => some (.normal (passes level d),t)

def walk (ops : Ops S) (i : ObjectId) (task : Task) : Heap S → List Key → Option (Outcome S Bool)
  | h, [] => some (.normal true,h)
  | h, k :: ks =>
    after (visit ops h i k task) fun ok t =>
      if ok then walk ops i task t ks else some (.normal false,t)

def run (ops : Ops S) (h : Heap S) (i : ObjectId) (task : Task) : Option (Outcome S Bool) :=
  after (beginTask ops h i task) fun ok t =>
    if ok then after (ops.keys t i) fun ks u => walk ops i task u ks
    else some (.normal false,t)

/-- Object.freeze, Object.seal, Object.isFrozen and Object.isSealed. -/
def apply (ops : Ops S) (h : Heap S) (v : Value) (task : Task) : Option (Outcome S Value) :=
  match v with
  | .primitive _ | .symbol _ =>
    match task with
    | .set _ => some (.normal v,h)
    | .check _ => some (.normal (.primitive (.flag true)),h)
  | .object i =>
    after (run ops h i task) fun ok t =>
      match task with
      | .set _ => if ok then some (.normal v,t) else some (.typeError,t)
      | .check _ => some (.normal (.primitive (.flag ok)),t)

variable {ops : Ops S} {h t : Heap S} {i : ObjectId} {level : Level} {k : Key} {ks : List Key}

theorem prevention_failed (no : ops.prevent h i = some (.normal false,t)) (level : Level) :
    run ops h i (.set level) = some (.normal false,t) ∧
    apply ops h (.object i) (.set level) = some (.typeError,t) := by
  have stop : run ops h i (.set level) = some (.normal false,t) := by
    rw [run,beginTask,no]
    rfl
  exact ⟨stop,by rw [apply,stop]; rfl⟩

theorem extensible_stops (yes : ops.extensible h i = some (.normal true,t)) (level : Level) :
    run ops h i (.check level) = some (.normal false,t) := by
  rw [run,beginTask,yes]
  rfl

theorem closed_first (yes : ops.prevent h i = some (.normal true,t))
    {u : Heap S} (keys : ops.keys t i = some (.normal ks,u)) (level : Level) :
    run ops h i (.set level) = walk ops i (.set level) u ks := by
  rw [run,beginTask,yes]
  change after (ops.keys t i) _ = _
  rw [keys]
  rfl

theorem sealed_direct (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) :
    visit ops h i k (.set .sealed) = changeKey ops h i k fixed := rfl

theorem vanished (gone : ops.own h i k = some (.normal none,t)) (ks : List Key) :
    walk ops i (.set .frozen) h (k::ks) = walk ops i (.set .frozen) t ks := by
  rw [walk,visit,gone]
  rfl

theorem reject_change {fields : Fields} (no : ops.define h i k fields = some (.normal false,t)) :
    changeKey ops h i k fields = some (.typeError,t) := by
  rw [changeKey,no]
  rfl

theorem stopped {d : Descriptor} (hit : ops.own h i k = some (.normal (some d),t))
    (bad : passes level d = false) (ks : List Key) :
    walk ops i (.check level) h (k::ks) = some (.normal false,t) := by
  rw [walk,visit,hit]
  change after (some (.normal (passes level d),t)) _ = _
  rw [bad]
  rfl

theorem raised {task : Task} {v : Value} (err : visit ops h i k task = some (.throwValue v,t))
    (ks : List Key) : walk ops i task h (k::ks) = some (.throwValue v,t) := by
  rw [walk,err]
  rfl

end JsProof.Objects.Integrity

import ObjectLineage

/-! ECMA-262 (2025) §7.3.21 OrdinaryHasInstance. The bound path
delegates to InstanceofOperator before any primitive test. The
prototype read and the membership walk may both throw and update
the heap. Their callers choose the appropriate internal methods. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.HasInstance

structure Ops (S : Type) where
  callable : Heap S → ObjectId → Bool
  target : Heap S → ObjectId → Option ObjectId
  delegate : Heap S → ObjectId → Value → Option (Outcome S Bool)
  prototype : Heap S → ObjectId → Option (Outcome S Value)
  walk : Heap S → ObjectId → ObjectId → Option (Outcome S Bool)

inductive Route where
  | stop
  | bound (target : ObjectId)
  | inspect (ctor value : ObjectId)

variable {S : Type}

def route (ops : Ops S) (h : Heap S) (ctor value : Value) : Route :=
  match ctor with
  | .object i =>
    if ops.callable h i then
      match ops.target h i with
      | some target => .bound target
      | none =>
        match value with
        | .object v => .inspect i v
        | _ => .stop
    else .stop
  | _ => .stop

def next (ops : Ops S) (v : ObjectId) : Outcome S Value → Option (Outcome S Bool)
  | (.throwValue e,t) => some (.throwValue e,t)
  | (.normal (.object p),t) => ops.walk t v p
  | (_,t) => some (.typeError,t)

def run (ops : Ops S) (h : Heap S) (ctor value : Value) : Option (Outcome S Bool) :=
  match route ops h ctor value with
  | .stop => some (.normal false,h)
  | .bound target => ops.delegate h target value
  | .inspect i v => (ops.prototype h i).bind (next ops v)

inductive Continued (ops : Ops S) (v : ObjectId) :
    Outcome S Value → Outcome S Bool → Prop where
  | fault : Continued ops v (.typeError,t) (.typeError,t)
  | thrown : Continued ops v (.throwValue e,t) (.throwValue e,t)
  | invalid : (∀ i, x ≠ .object i) → Continued ops v (.normal x,t) (.typeError,t)
  | walked : ops.walk t v p = some out → Continued ops v (.normal (.object p),t) out

def ResultOf (ops : Ops S) (h : Heap S) (ctor value : Value) (out : Outcome S Bool) : Prop :=
  match route ops h ctor value with
  | .stop => out = (.normal false,h)
  | .bound target => ops.delegate h target value = some out
  | .inspect i v => ∃ first, ops.prototype h i = some first ∧ Continued ops v first out

variable {ops : Ops S} {h t : Heap S} {ctor value : Value} {i j v : ObjectId}
  {first : Outcome S Value} {out other : Outcome S Bool}

theorem next_iff : next ops v first = some out ↔ Continued ops v first out := by
  constructor
  · intro hit
    obtain ⟨r,s⟩ := first
    cases r with
    | typeError => cases hit; exact .fault
    | throwValue => cases hit; exact .thrown
    | normal x =>
      cases x with
      | object => exact .walked hit
      | _ => cases hit; exact .invalid (by intro id eq; cases eq)
  · intro proof
    cases proof with
    | thrown | fault => rfl
    | walked ok => exact ok
    | @invalid x _ bad =>
      cases x with
      | object k => exact False.elim (bad k rfl)
      | _ => rfl

theorem run_iff : run ops h ctor value = some out ↔ ResultOf ops h ctor value out := by
  unfold run ResultOf
  cases route ops h ctor value with
  | stop =>
    constructor
    · intro ok; cases ok; rfl
    · intro ok; cases ok; rfl
  | bound => exact Iff.rfl
  | inspect =>
    constructor
    · intro hit
      obtain ⟨step,read,rest⟩ := Assign.bind_some_iff.mp hit
      exact ⟨step,read,next_iff.mp rest⟩
    · rintro ⟨step,read,rest⟩
      exact Assign.bind_some_iff.mpr ⟨step,read,next_iff.mpr rest⟩

theorem deterministic (a : ResultOf ops h ctor value out)
    (b : ResultOf ops h ctor value other) : out = other :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem not_callable (no : ops.callable h i = false) :
    run ops h (.object i) value = some (.normal false,h) := by
  unfold run route
  dsimp only
  rw [no]
  rfl

theorem bound_first (yes : ops.callable h i = true) (target : ops.target h i = some j) :
    run ops h (.object i) value = ops.delegate h j value := by
  unfold run route
  dsimp only
  rw [yes,target]
  rfl

theorem primitive (yes : ops.callable h i = true) (ordinary : ops.target h i = none)
    (notRef : ∀ j, value ≠ .object j) :
    run ops h (.object i) value = some (.normal false,h) := by
  unfold run route
  dsimp only
  rw [yes,ordinary]
  cases value with
  | object j => exact False.elim (notRef j rfl)
  | _ => rfl

theorem getter_fault {e} (yes : ops.callable h i = true) (ordinary : ops.target h i = none)
    (exception : ops.prototype h i = some (.throwValue e,t)) :
    run ops h (.object i) (.object v) = some (.throwValue e,t) := by
  unfold run route
  dsimp only
  rw [yes,ordinary]
  change (ops.prototype h i).bind (next ops v) = _
  rw [exception]; rfl

def ordinaryWalk (h : Heap S) (v p : ObjectId) : Option (Outcome S Bool) := do
  return (.normal (← Lineage.contains h v p),h)

theorem ordinary_iff {p b}
    (ok : ordinaryWalk h v p = some (.normal b,t)) :
    t = h ∧ (b = true ↔ Reach h v p) := by
  obtain ⟨answer,path,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨rfl,Lineage.contains_iff path⟩

end JsProof.Objects.HasInstance

import ObjectModel

/-!
ECMAScript 2027 draft §§7.5, 27.3 and 27.4. The internal slot map is
separate from public properties. Pending entries are stored newest first.
Taking a list for disposal marks its source closed before user code runs.
An empty list of calls therefore covers both an already-disposed receiver
and the first disposal of a new stack, with distinct input transitions.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources

inductive Kind where
  | sync | async
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.name : Kind → String
  | .sync => "DisposableStack"
  | .async => "AsyncDisposableStack"

def Kind.dispose : Kind → String
  | .sync => "dispose"
  | .async => "disposeAsync"

/-- The observable user call after entering a built-in adoption closure.
A methodless async entry requires an Await but no call. -/
inductive Entry where
  | defer (fn : ObjectId)
  | adopt (fn : ObjectId) (value : Value)
  | use (fn receiver : ObjectId)
  | wrapped (fn receiver : ObjectId) -- sync disposer adapted for an async stack
  | awaitOnly
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Phase where
  | pending (newestFirst : List Entry)
  | disposed
  deriving Repr, DecidableEq, Lean.ToExpr

structure Slots (S : Type) where
  store : S
  errorData : ObjectId → Bool := fun _ => false
  stacks : ObjectId → Option (Kind × Phase) := fun _ => none

abbrev State (S : Type) := Heap (Slots S)
variable {S : Type}

def read (k : Kind) (x : Value) (h : State S) : Option Phase := do
  let .object i := x | none
  let (actual,phase) ← h.extra.stacks i
  if actual = k then some phase else none

def install (i : ObjectId) (k : Kind) (phase : Phase) (h : State S) : State S :=
  let slots := fun j => if j = i then some (k,phase) else h.extra.stacks j
  {h with extra := {h.extra with stacks := slots}}

def allocate (k : Kind) (proto : ObjectId) (entries : List Entry) (h : State S) :=
  let (i,t) := h.allocate {prototype := some proto}
  (i,install i k (.pending entries) t)

def create (k : Kind) (proto : ObjectId) (h : State S) := allocate k proto [] h

inductive Failure where
  | typeError | referenceError
  deriving Repr, DecidableEq

/-- For adopt, defer, move and use, this check precedes validation
of callback arguments and any user-defined property access. -/
def openStack (k : Kind) (x : Value) (h : State S) : Except Failure (List Entry) :=
  match read k x h with
  | none => .error .typeError
  | some .disposed => .error .referenceError
  | some (.pending entries) => .ok entries

def disposed (k : Kind) (x : Value) (h : State S) : Completion Bool :=
  match read k x h with
  | none => .typeError
  | some .disposed => .normal true
  | some (.pending _) => .normal false

def beginDispose (k : Kind) (x : Value) (h : State S) : Outcome (Slots S) (List Entry) :=
  match x,read k x h with
  | .object i,some (.pending entries) => (.normal entries,install i k .disposed h)
  | .object _,some .disposed => (.normal [],h)
  | _,_ => (.typeError,h)

def move (k : Kind) (proto : ObjectId) (x : Value) (h : State S) :
    Except Failure ObjectId × State S :=
  match x,openStack k x h with
  | .object i,.ok entries =>
    let (j,t) := allocate k proto entries h
    (.ok j,install i k .disposed t)
  | _,.error e => (.error e,h)
  | _,_ => (.error .typeError,h)

variable {k k' : Kind} {h : State S} {i j : ObjectId} {phase : Phase}

theorem installed (h : State S) (i : ObjectId) (k : Kind) (phase : Phase) :
    (install i k phase h).extra.stacks i = some (k,phase) := ite_eq_left rfl

theorem frame (other : j ≠ i) (k : Kind) (phase : Phase) (h : State S) :
    (install i k phase h).extra.stacks j = h.extra.stacks j := ite_eq_right other

theorem own (slot : h.extra.stacks i = some (k,phase)) :
    read k (.object i) h = some phase := by simp only [read,slot,Option.bind_eq_bind,
      Option.bind_some,ite_true]

theorem incompatible (slot : h.extra.stacks i = some (k',phase)) (wrong : k' ≠ k) :
    read k (.object i) h = none := by simp only [read,slot,Option.bind_eq_bind,
      Option.bind_some,wrong,ite_false]

theorem absent (missing : h.extra.stacks i = none) (k : Kind) :
    read k (.object i) h = none := by simp only [read,missing,Option.bind_eq_bind,Option.bind_none]

theorem allocated (h : State S) (k : Kind) (proto : ObjectId) (entries : List Entry) :
    let (j,t) := allocate k proto entries h
    h.node j = none ∧ t.node j = some {prototype := some proto} ∧
    t.extra.stacks j = some (k,.pending entries) ∧
    (∀ i o, h.node i = some o → t.node i = some o ∧ t.extra.stacks i = h.extra.stacks i) ∧
    t.extra.store = h.extra.store := by
  let obj : Object := {prototype := some proto}
  have fresh := h.allocate_fresh obj
  refine ⟨fresh,h.node_allocate obj,installed ..,?_,rfl⟩
  intro i o present
  have ne : i ≠ (h.allocate obj).1 := by
    intro eq
    rw [eq,fresh] at present
    cases present
  exact ⟨Heap.allocate_preserves present obj,frame ne ..⟩

theorem closed (hit : h.extra.stacks i = some (k,.disposed)) :
    disposed k (.object i) h = .normal true ∧
    openStack k (.object i) h = .error .referenceError ∧
    beginDispose k (.object i) h = (.normal [],h) := by
  simp only [disposed,openStack,beginDispose,own hit,and_self]

theorem started {entries} (hit : h.extra.stacks i = some (k,.pending entries)) :
    let t := install i k .disposed h
    disposed k (.object i) h = .normal false ∧
    beginDispose k (.object i) h = (.normal entries,t) ∧
    t.nodes = h.nodes ∧ t.extra.store = h.extra.store ∧
    disposed k (.object i) t = .normal true ∧
    openStack k (.object i) t = .error .referenceError ∧
    beginDispose k (.object i) t = (.normal [],t) := by
  refine ⟨?_,?_,rfl,rfl,closed (installed ..)⟩
  · rw [disposed,own hit]
  · simp only [beginDispose,own hit]

theorem moved {entries o} (node : h.node i = some o)
    (hit : h.extra.stacks i = some (k,.pending entries)) (proto : ObjectId) :
    ∃ j t, move k proto (.object i) h = (.ok j,t) ∧ i ≠ j ∧
      h.node j = none ∧ t.node j = some {prototype := some proto} ∧ t.node i = some o ∧
      t.extra.stacks i = some (k,.disposed) ∧ t.extra.stacks j = some (k,.pending entries) ∧
      t.extra.store = h.extra.store := by
  obtain ⟨fresh,made,slot,kept,_⟩ := allocated h k proto entries
  have ne : i ≠ (allocate k proto entries h).1 := by
    intro eq
    have bad : h.node i = none := Eq.trans (congrArg h.node eq) fresh
    rw [bad] at node
    cases node
  refine ⟨_,install i k .disposed (allocate k proto entries h).2,?_,ne,fresh,made,
    (kept _ _ node).1,installed ..,?_,rfl⟩
  · simp only [move,openStack,own hit]
  · exact (frame (Ne.symm ne) ..).trans slot

end JsProof.Objects.Resources

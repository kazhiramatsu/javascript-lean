import Test262BindingSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
An unsupported transition has no result. An abrupt completion carries a
post-state. In particular, effects before a throw remain visible to the
caller. Fresh identifiers track identity of every allocated object here.
-/

inductive Field where
  | data (v : Value) (enumerable : Bool)
  | fixed (v : Value)
  | accessor (get : Option (List Instruction)) (set : Setter)
  | hiddenSetter (set : Setter)
  | getter (code : List Instruction) (enumerable : Bool)
  deriving Repr

def Field.visible : Field → Bool
  | .data _ b | .getter _ b => b
  | .accessor .. | .fixed _ => true
  | .hiddenSetter _ => false

abbrev Fields := List (Key × Field)

inductive Cell where
  | array (values : List Value)
  | object (entries : Fields)
  | callable (kind : FunctionKind) (name : Value)
  | generator (pending : Option (List Instruction))
  | iterable (method : IteratorMethod)
  | iterator (step : Next) (onReturn : ReturnCode)
  | arguments (length : Nat)
  deriving Repr

inductive Event where
  | get (object : Nat) (key : Key)
  | set (object : Nat) (key : Key) (value : Value)
  | copy (key : Key)
  | acquire
  | step (needValue : Bool)
  | close
  | write (x : String) (v : Value)
  | interrupt (e : Error)
  | suspended
  | invoked
  | constructed
  | getter (isStatic : Bool)
  | checkedBrand (isStatic : Bool)
  | catchValue
  | entered
  | asserted
  deriving Repr, DecidableEq

structure State where
  -- Names of the wrapper function, method holder and fixed receiver.
  -- Direct access through these names is outside the value grammar.
  reserved : List String := []
  globals : List (String × Value) := []
  lexical : List String := []
  locals : List (String × Option Value) := []
  routines : List (String × Routine) := []
  arrayMethod : ArrayMethod := .standard
  heap : List (Nat × Cell) := []
  nextId : Nat := 0
  history : List Event := []
  checks : Nat := 0
  deriving Repr

def State.push (s : State) (e : Event) : State := { s with history := e :: s.history }

def lookup {α β} [DecidableEq α] (key : α) : List (α × β) → Option β
  | [] => none
  | (other, item) :: more => if key = other then some item else lookup key more

theorem lookup_here {α β} [DecidableEq α] (key : α) (v : β) (xs : List (α × β)) :
    lookup key ((key, v) :: xs) = some v := by
  rw [lookup, ite_eq_left rfl]

theorem lookup_there {α β} [DecidableEq α] {k j : α} (h : k ≠ j)
    (v : β) (xs : List (α × β)) : lookup k ((j, v) :: xs) = lookup k xs := by
  rw [lookup, ite_eq_right h]

def State.put (s : State) (id : Nat) (cell : Cell) : State :=
  { s with heap := (id, cell) :: s.heap }

def State.allocate (s : State) (cell : Cell) : State :=
  { s.put s.nextId cell with nextId := s.nextId + 1 }

theorem State.fresh (s : State) (cell : Cell) :
    lookup s.nextId (s.allocate cell).heap = some cell := lookup_here _ _ _

theorem State.preserved (s : State) (cell : Cell) {id} (other : id < s.nextId) :
    lookup id (s.allocate cell).heap = lookup id s.heap := lookup_there (Nat.ne_of_lt other) _ _

theorem State.identities (s : State) (a b : Cell) :
    s.nextId ≠ (s.allocate a).nextId ∧
    lookup s.nextId ((s.allocate a).allocate b).heap = some a := by
  exact ⟨Nat.ne_of_lt (Nat.lt_succ_self _),
    ((s.allocate a).preserved b (Nat.lt_succ_self _)).trans (s.fresh a)⟩

abbrev Step (α : Type) := Option (Except Error α × State)

structure Action (α : Type) where
  run : State → Step α

def Action.pure (a : α) : Action α := ⟨fun s => some (.ok a, s)⟩

def Action.bind (a : Action α) (k : α → Action β) : Action β :=
  ⟨fun s => match a.run s with
    | none => none
    | some (.error e, t) => some (.error e, t)
    | some (.ok v, t) => (k v).run t⟩

instance : Monad Action where
  pure := Action.pure
  bind := Action.bind

def unsupported : Action α := ⟨fun _ => none⟩
def snapshot : Action State := ⟨fun s => some (.ok s, s)⟩
def changeState (f : State → State) : Action Unit := ⟨fun s => some (.ok (), f s)⟩
def log (e : Event) : Action Unit := changeState (fun s => s.push e)
def failWith (e : Error) : Action α := ⟨fun s => some (.error e, s.push (.interrupt e))⟩
def require (v : Bool) : Action Unit := if v then pure () else unsupported
def need : Option α → Action α
  | none => unsupported
  | some v => pure v
def allocate (cell : Cell) : Action Value :=
  ⟨fun s => some (.ok (.obj s.nextId), s.allocate cell)⟩
def cellAt (id : Nat) : Action Cell := do need (lookup id (← snapshot).heap)

theorem normal_bind {a : Action α} {s t v} (h : a.run s = some (.ok v,t)) (k : α → Action β) :
    (a >>= k).run s = (k v).run t := by
  change (a.bind k).run s = _
  rw [Action.bind]; dsimp only; rw [h]

theorem abrupt_bind {a : Action α} {s t e} (h : a.run s = some (.error e,t)) (k : α → Action β) :
    (a >>= k).run s = some (.error e,t) := by
  change (a.bind k).run s = _
  rw [Action.bind]; dsimp only; rw [h]

theorem unknown_bind {a : Action α} {s} (h : a.run s = none) (k : α → Action β) :
    (a >>= k).run s = none := by
  change (a.bind k).run s = _
  rw [Action.bind]; dsimp only; rw [h]

def checked (ok : Bool) : Action Unit :=
  if ok then changeState (fun s => { s.push .asserted with checks := s.checks + 1 })
  else unsupported

-- The error harness catches exactly the requested constructor in the
-- current realm, with the same heap and counters.
def observeFailure (expected : Error) (a : Action Unit) : Action Unit :=
  ⟨fun s => match a.run s with
    | some (.error e, t) => (checked (decide (e = expected))).run t
    | _ => none⟩

theorem observed_iff {a : Action Unit} {s t e} :
    (observeFailure e a).run s = some (.ok (), t) ↔
    ∃ u, a.run s = some (.error e, u) ∧
      t = { u.push .asserted with checks := u.checks + 1 } := by
  constructor
  · intro hit
    rw [observeFailure] at hit
    dsimp only at hit
    cases step : a.run s with
    | none => rw [step] at hit; cases hit
    | some r =>
      rcases r with ⟨v,u⟩
      rw [step] at hit
      cases v with
      | ok => cases hit
      | error actual =>
        change (checked (decide (actual = e))).run u = _ at hit
        by_cases eq : actual = e
        · subst actual
          rw [decide_eq_true rfl] at hit
          cases hit
          exact ⟨u,rfl,rfl⟩
        · rw [decide_eq_false eq] at hit
          cases hit
  · rintro ⟨u,step,rfl⟩
    rw [observeFailure]
    dsimp only
    rw [step]
    change (checked (decide (e = e))).run u = _
    rw [decide_eq_true rfl]
    rfl

end JsProof.Test262.Destructuring

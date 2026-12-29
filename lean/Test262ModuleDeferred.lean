import Test262ModuleNamespaceInternal

/-!
Synchronous evaluation of a linked, deferred dependency. The body can
update an arbitrary host state before returning or throwing. A completed
evaluation is reused by *all* later requests for this module identity.
A read of an ordinary key does not inspect the cached completion.

This layer assumes the dependency is ready for synchronous evaluation.
Top-level await and re-entry while a body runs need a separate transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleDeferred
open ModuleLive ModuleNamespace
open Values

abbrev Result := Except Runtime.Error
abbrev Body (σ : Type) (ε : Type := Runtime.Error) := σ → Except ε Unit × σ

structure Cell (σ : Type) (ε : Type := Runtime.Error) where
  state : σ
  cached : Option (Except ε Unit) := none

abbrev Action (σ α : Type) := Cell σ → Result α × Cell σ

variable {σ α β : Type}

def finish (x : α) : Action σ α := fun c => (.ok x,c)
def raise (e : Runtime.Error) : Action σ α := fun c => (.error e,c)

def next (f : Action σ α) (g : α → Action σ β) : Action σ β := fun c =>
  match f c with
  | (.ok x,k) => g x k
  | (.error e,k) => (.error e,k)

/-- An evaluation error can be an arbitrary value, including an object
    with an allocation identity. Store it verbatim for subsequent reads. -/
def evaluate {ε : Type} (body : Body σ ε) (c : Cell σ ε) : Except ε Unit × Cell σ ε :=
  match c.cached with
  | some result => (result,c)
  | none =>
    let (result,s) := body c.state
    (result,⟨s,some result⟩)

theorem first {ε : Type} {body : Body σ ε} {s t result} (h : body s = (result,t)) :
    evaluate body ⟨s,none⟩ = (result,⟨t,some result⟩) := by
  simp only [evaluate,h]

theorem memoized {ε : Type} {body : Body σ ε} {c d result} (h : evaluate body c = (result,d)) :
    d.cached = some result ∧ ∀ other, evaluate other d = (result,d) := by
  cases c with
  | mk s cached =>
    cases cached with
    | some v => cases h; exact ⟨rfl,fun _ => rfl⟩
    | none =>
      cases run : body s with
      | mk r t =>
        rw [show evaluate body ⟨s,none⟩ = _ from first run] at h
        cases h
        exact ⟨rfl,fun _ => rfl⟩

/-- The export list is fixed at link time. Values are read from the
    post-evaluation state. A binding read may still signal a TDZ. -/
structure Linked (σ : Type) where
  body : Body σ
  names : List String
  binding : σ → String → Result V

def exports (m : Linked σ) : Action σ (List String) :=
  next (evaluate m.body) fun _ => finish m.names

/-- A deferred namespace treats "then" as an ordinary, absent key even
    when the export list contains that name. Symbols use the same path. -/
def mapped : Key → Option String
  | .name name => if name = "then" then none else some name
  | _ => none

def ordinary : Key → Option Descriptor
  | .tag => some ⟨string "Deferred Module",false,false,false⟩
  | _ => none

def has (m : Linked σ) (k : Key) : Action σ Bool :=
  match mapped k with
  | none => finish (ordinary k).isSome
  | some x => next (exports m) fun names => finish (names.any (fun y => decide (x = y)))

def own (m : Linked σ) (k : Key) : Action σ (Option Descriptor) :=
  match mapped k with
  | none => finish (ordinary k)
  | some x => next (exports m) fun names =>
    if names.any (fun y => decide (x = y)) then fun c =>
      match m.binding c.state x with
      | .ok v => (.ok (some (exported v)),c)
      | .error e => (.error e,c)
    else finish none

def get (m : Linked σ) (k : Key) : Action σ V :=
  next (own m k) fun d => finish ((d.map (·.value)).getD undef)

def defineOwn (m : Linked σ) (k : Key) (change : Change) : Action σ Bool :=
  next (own m k) fun d => finish (d.any fun desc => compatible desc change)

def deleteKey (m : Linked σ) (k : Key) : Action σ Bool :=
  next (has m k) fun present => finish (!present)

def setKey (_m : Linked σ) (_k : Key) (_value : V) : Action σ Bool := finish false

def keys (m : Linked σ) : Action σ (List Key) :=
  next (exports m) fun names => finish (names.map Key.name ++ [.tag])

def createData (m : Linked σ) (k : Key) (v : V) : Action σ Bool :=
  defineOwn m k {value := some v, configurable := some true, enumerable := some true, writable := some true}

/-- OrdinarySetWithOwnDescriptor for a writable data property on the
    base chain. The receiver is the namespace returned by super(). -/
def receiverSet (m : Linked σ) (k : Key) (v : V) : Action σ Bool :=
  next (own m k) fun d =>
    match d with
    | none => createData m k v
    | some desc => if desc.writable then defineOwn m k {value := some v}
        else finish false

theorem then_absent (m : Linked σ) (s : Cell σ) :
    get m (.name "then") s = (.ok undef,s) ∧
    has m (.name "then") s = (.ok false,s) ∧
    own m (.name "then") s = (.ok none,s) ∧
    deleteKey m (.name "then") s = (.ok true,s) := ⟨rfl,rfl,rfl,rfl⟩

theorem tag_value (m : Linked σ) (s : Cell σ) :
    get m .tag s = (.ok (string "Deferred Module"),s) := rfl

theorem immutable (m : Linked σ) (k : Key) (v : V) (s : Cell σ) :
    setKey m k v s = (.ok false,s) := rfl

theorem denied {m : Linked σ} {s t e} (h : m.body s = (.error e,t)) :
    keys m ⟨s,none⟩ = (.error e,⟨t,some (.error e)⟩) ∧
    ∀ x, mapped x ≠ none →
      get m x ⟨t,some (.error e)⟩ = (.error e,⟨t,some (.error e)⟩) := by
  constructor
  · simp only [keys,next,exports,first h]
  · intro x hx
    cases name : mapped x with
    | none => exact False.elim (hx name)
    | some _ => rw [get,own,name]; rfl

theorem exported_list {m : Linked σ} {s t} (h : m.body s = (.ok (),t)) :
    keys m ⟨s,none⟩ = (.ok (m.names.map Key.name ++ [.tag]),⟨t,some (.ok ())⟩) := by
  simp only [keys,next,exports,first h,finish]

end JsProof.Test262.ModuleDeferred

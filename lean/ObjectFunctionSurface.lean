import ObjectDelete
import ObjectDefineProperty
import ObjectRules
import ObjectAssignPlan

/-! Ordinary reads and writes of the own name and length data slots of
functions. Prototype lookup uses the same receiver as [[Set]]. Each
Object.defineProperty literal gets a fresh ordinary attributes object. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.FunctionSurface

abbrev V := Value
abbrev Store := Heap Unit
def ascii (s : String) := (bytes s).map Char.toNat
def key (s : String) : Key := .string (ascii s)
def num (n : Nat) : V := .primitive (.number (.ofNat n))
def flag (b : Bool) : V := .primitive (.flag b)
def str (s : String) : V := .primitive (.text (ascii s))
def info (v : V) := Descriptor.data v false false true
def intrinsic (id : ObjectId) : Descriptor := .data (.object id) true false true
def call : Calls Unit := fun _ _ _ h => (.typeError,h)

def read (h : Store) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← get call h i k (.object i) 4 | none
  return v

def has (h : Store) (i : ObjectId) (k : Key) : Option Bool := do
  return (← search h i k 4).isSome

def own (h : Store) (i : ObjectId) (k : Key) : Option Bool := do
  return ((← h.node i).own k).isSome

def erase (h : Store) (i : ObjectId) (k : Key) : Option (Bool × Store) := do
  let (.normal ok,t) ← Deletion.remove h i k | none
  return (ok,t)

/-- The internal boolean is exposed even for a silent sloppy failure. -/
def write (h : Store) (i : ObjectId) (k : Key) (v : V) : Option (Bool × Store) := do
  let (.normal ok,t) ← set call h i k v (.object i) 4 | none
  return (ok,t)

def putValue (strict : Bool) (v : V) (ok : Bool) : Completion V :=
  if strict && !ok then .typeError else .normal v

def attributes (root : ObjectId) (v : V) (cfg : Option Bool) : Object :=
  let a : Object := { prototype:=some root, properties:=[(key "value",.fresh v)] }
  match cfg with
  | none => a
  | some b => a.put (key "configurable") (.fresh (flag b))

def hooks : Properties.Hooks Unit := ⟨call,fun _ _ => false⟩

def define (root : ObjectId) (h : Store) (i : ObjectId) (k : Key) (v : V)
    (cfg : Option Bool := none) : Option Store := do
  let (id,g) := h.allocate (attributes root v cfg)
  let (.normal (.object answer),t) ←
    Properties.defineProperty .object hooks g 4 (.object i) k (.object id) | none
  if answer = i then return t else none

variable {h t : Store} {root i : ObjectId} {k : Key} {v : V} {b : Bool} {cfg : Option Bool}

theorem read_get (ok : read h i k = some v) :
    Get call h i k (.object i) 4 (.normal v,h) := by
  apply get_iff.mpr
  unfold read get at *
  cases found : search h i k 4 with
  | none => rw [found] at ok; cases ok
  | some hit =>
    rw [found] at ok
    cases hit with
    | none => cases ok; rfl
    | some item =>
      obtain ⟨j,d⟩ := item
      cases d with
      | data => cases ok; rfl
      | accessor getter _ _ _ => cases getter <;> cases ok; rfl

theorem has_search (ok : has h i k = some b) :
    ∃ hit, Search h i k 4 hit ∧ hit.isSome = b := by
  obtain ⟨hit,got,r⟩ := Assign.bind_some_iff.mp ok
  cases r
  exact ⟨hit,search_iff.mpr got,rfl⟩

theorem own_at (ok : own h i k = some b) :
    ∃ obj, h.node i = some obj ∧ (obj.own k).isSome = b := by
  obtain ⟨obj,got,r⟩ := Assign.bind_some_iff.mp ok
  cases r
  exact ⟨obj,got,rfl⟩

theorem erased (ok : erase h i k = some (b,t)) :
    Deletion.Removed h i k (.normal b,t) := by
  obtain ⟨⟨c,g⟩,step,r⟩ := Assign.bind_some_iff.mp ok
  cases c <;> cases r
  exact Deletion.remove_iff.mp step

theorem written (ok : write h i k v = some (b,t)) :
    Set call h i k v (.object i) 4 (.normal b,t) := by
  obtain ⟨⟨c,g⟩,step,r⟩ := Assign.bind_some_iff.mp ok
  cases c <;> cases r
  exact set_iff.mpr step

theorem rejected (ok : write h i k v = some (false,t)) :
    Set call h i k v (.object i) 4 (.normal false,t) ∧
    putValue false v false = .normal v ∧ putValue true v false = .typeError :=
  ⟨written ok,rfl,rfl⟩

theorem defined (ok : define root h i k v cfg = some t) :
    let (id,g) := h.allocate (attributes root v cfg)
    ∃ d m before after, Properties.toDescriptor hooks g 4 (.object id) = some (.normal d,m) ∧
      d.valid = true ∧ m.node i = some before ∧ Properties.Applied before k d after ∧
      t.node i = some after ∧ t = m.setNode i after := by
  obtain ⟨⟨c,g⟩,step,r⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal x =>
    cases x with
    | object j =>
      change (if j = i then some g else none) = some t at r
      split at r
      · rename_i eq
        cases eq; cases r; exact Properties.successful_definition step
      · cases r
    | _ => cases r
  | _ => cases r

end JsProof.Objects.FunctionSurface

import Test262DefaultsSyntax

/-!
ECMA-262 (2025) 10.2.11. All formal names get lexical cells before
the first initializer runs. A cell can be absent, uninitialized or
initialized to a JavaScript value (including undefined). An unavailable
global is outside the model. It does not manufacture a ReferenceError.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

abbrev Cells := List (String × Option Item)

structure Env where
  globals : Globals
  locals : Cells := []
  deriving Repr

inductive Status (α : Type) where
  | value (a : α)
  | raised (kind : Expected)
  deriving Repr

abbrev Effect (α : Type) := Status α × Env

def lookup (x : String) : List (String × α) → Option α
  | [] => none
  | (name,v) :: rest => if x = name then some v else lookup x rest

def Env.enter (globals : Globals) (ps : List Formal) : Env :=
  ⟨globals,ps.map fun f => (f.name,none)⟩

def Env.cell (e : Env) (x : String) : Option (Option Item) :=
  match lookup x e.locals with
  | some entry => some entry
  | none => (lookup x e.globals).map some

def Env.read (e : Env) (x : String) : Option (Status Item) :=
  match e.cell x with
  | none => none
  | some none => some (.raised .reference)
  | some (some d) => some (.value d)

def Env.bind (e : Env) (name : String) (v : Item) : Env :=
  {e with locals := (name,some v) :: e.locals}

def Env.write (e : Env) (name : String) (v : Item) : Env :=
  if (lookup name e.locals).isSome then e.bind name v
  else {e with globals := (name,v) :: e.globals}

def Env.bump (e : Env) (name : String) : Option (Effect Item) := do
  match ← e.read name with
  | .raised kind => return (.raised kind,e)
  | .value (.num n) =>
    if n < 9007199254740991 then return (.value (.num (n+1)),e.write name (.num (n+1)))
    else none
  | _ => none

def Input.eval (e : Env) : Input → Option (Status Item)
  | .constant d => some (.value d)
  | .localRef name => e.read name

def actuals (globals : Globals) : List Input → Option (List Item)
  | [] => some []
  | x :: xs => do
    let .value d ← x.eval ⟨globals,[]⟩ | none
    return d :: (← actuals globals xs)

def Initializer.eval (e : Env) : Initializer → Option (Effect Item)
  | .atom x => do return (← x.eval e,e)
  | .increment x => e.bump x
  | .throwHarness => some (.raised .harness,e)

theorem local_cell {ps name} (present : name ∈ (ps : List Formal).map Formal.name) (gs) :
    lookup name (Env.enter gs ps).locals = some none := by
  induction ps with
  | nil => cases present
  | cons f rest ih =>
    change lookup name ((f.name,none) :: (Env.enter gs rest).locals) = _
    rw [lookup]
    split
    · rfl
    · rename_i ne
      cases present with
      | head => exact False.elim (ne rfl)
      | tail _ member => exact ih member

theorem initial_tdz {ps name} (present : name ∈ (ps : List Formal).map Formal.name) (gs) :
    (Env.enter gs ps).read name = some (.raised .reference) := by
  rw [Env.read,Env.cell,local_cell present gs]

theorem Env.bound (e : Env) (name : String) (v : Item) :
    (e.bind name v).read name = some (.value v) := by
  have hit : lookup name (e.bind name v).locals = some (some v) := by
    rw [bind,lookup,ite_eq_left rfl]
  rw [read,cell,hit]

theorem Env.other (e : Env) {x y : String} (ne : x ≠ y) (v : Item) :
    (e.bind y v).cell x = e.cell x := by
  have hit : lookup x (e.bind y v).locals = lookup x e.locals := by
    rw [bind,lookup,ite_eq_right ne]
  unfold cell
  rw [hit] <;> rfl

theorem Env.bind_preserves_tdz {e : Env} {x y} (ne : x ≠ y) (v : Item)
    (waiting : e.cell x = some none) :
    (e.bind y v).read x = some (.raised .reference) := by
  rw [read,other e ne,waiting]

theorem reference_cause {e : Env} {x} :
    e.read x = some (.raised .reference) ↔ e.cell x = some none := by
  rw [Env.read]
  cases e.cell x with
  | none => constructor <;> intro h <;> cases h
  | some cell =>
    cases cell with
    | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | some _ => constructor <;> intro h <;> cases h

theorem bumps_global {e : Env} {x n}
    (external : lookup x e.locals = none) (value : lookup x e.globals = some (.num n))
    (exactSum : n < 9007199254740991) :
    e.bump x = some (.value (.num (n+1)),{e with globals := (x,.num (n+1)) :: e.globals}) := by
  have d : e.read x = some (.value (.num n)) := by
    rw [Env.read,Env.cell,external,value]
    rfl
  rw [Env.bump,d]
  change (if n < 9007199254740991 then
    some (Status.value (Item.num (n+1)),e.write x (.num (n+1))) else none) = _
  rw [ite_eq_left exactSum,Env.write,external] <;> rfl

theorem bumps_local {e : Env} {x n}
    (value : lookup x e.locals = some (some (.num n)))
    (exactSum : n < 9007199254740991) :
    e.bump x = some (.value (.num (n+1)),e.bind x (.num (n+1))) := by
  have d : e.read x = some (.value (.num n)) := by
    rw [Env.read,Env.cell,value]
  rw [Env.bump,d]
  change (if n < 9007199254740991 then
    some (Status.value (Item.num (n+1)),e.write x (.num (n+1))) else none) = _
  rw [ite_eq_left exactSum,Env.write,value] <;> rfl
end JsProof.Test262.Defaults

import Test262ModuleDynamicJobs
import Test262DynamicErroredError

/-!
Projected execution of five linked module records. The records carry DFS state, asynchronous dependencies, the cycle root, stored error identity and optional top-level capability. Async body evaluation and the awaited fulfilled promise use separate actual slots in the shared FIFO machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open Async (Outcome)
open ModuleDynamic (returned)

inductive Vertex where
  | entry | b | c | a | x
  deriving Repr, DecidableEq

structure Table (α : Type) where
  entry : α
  b : α
  c : α
  a : α
  x : α
  deriving Repr, DecidableEq

def Table.fill {α : Type} (v : α) : Table α := ⟨v,v,v,v,v⟩

def Table.get {α : Type} (s : Table α) : Vertex → α
  | .entry => s.entry
  | .b => s.b
  | .c => s.c
  | .a => s.a
  | .x => s.x

def Table.set {α : Type} (s : Table α) (k : Vertex) (v : α) : Table α :=
  match k with
  | .entry => {s with entry := v}
  | .b => {s with b := v}
  | .c => {s with c := v}
  | .a => {s with a := v}
  | .x => {s with x := v}

theorem Table.here {α : Type} (s : Table α) (k : Vertex) (v : α) :
    (s.set k v).get k = v := by cases k <;> rfl

theorem Table.other {α : Type} (s : Table α) {i j} (ne : i ≠ j) (v : α) :
    (s.set i v).get j = s.get j := by cases i <;> cases j <;> first | rfl | exact False.elim (ne rfl)

inductive Action where
  | empty | wait | failAfterWait
  deriving Repr, DecidableEq

structure Module where
  requests : List Vertex
  action : Action
  deriving Repr, DecidableEq

abbrev Plan := Table Module

-- The names and error text come from the files. This abstract graph
-- describes their roles and retains the static dependency order.
def plan : Plan :=
  ⟨⟨[.b,.x],.empty⟩,⟨[.c],.failAfterWait⟩,⟨[.a],.wait⟩,
   ⟨[.b],.wait⟩,⟨[.a],.wait⟩⟩

inductive Status where
  | linked | active | waiting | done
  deriving Repr, DecidableEq

structure Cell where
  status : Status := .linked
  index : Nat := 0
  low : Nat := 0
  root : Option Vertex := none
  order : Option Nat := none
  pending : Nat := 0
  parents : List Vertex := []
  failure : Option Nat := none
  capability : Option Nat := none
  deriving Repr, DecidableEq

inductive Job where
  | resume (module : Vertex) (body : Nat)
  | complete (module : Vertex)
  | publish (promise : Nat)
  | caught (module : Vertex)
  deriving Repr, DecidableEq

abbrev Tasks := Async.State Job

structure State where
  cells : Table Cell := Table.fill {}
  stack : List Vertex := []
  nextIndex : Nat := 0
  nextOrder : Nat := 0
  started : List Vertex := []
  completed : List Vertex := []
  rejected : List Vertex := []
  skipped : List Vertex := []
  tasks : Tasks := {}
  deriving Repr

def State.cell (s : State) (v : Vertex) := s.cells.get v

def State.put (s : State) (v : Vertex) (r : Cell) : State :=
  {s with cells := s.cells.set v r}

def rejected (id : Nat) : Outcome := .rejected (.object id)

def zero : Outcome := .fulfilled (.scalar (.number .posZero))

-- A fresh body capability delivers ExecuteAsyncModule's reaction.
-- An already fulfilled native promise for zero queues Await's resumption.
def launch (v : Vertex) (s : State) : Option State := do
  let i := s.tasks.fresh
  let t ← s.tasks.alloc.subscribe i (.complete v)
  let ready ← t.alloc.settle (i+1) zero
  let resumed ← ready.subscribe (i+1) (.resume v i)
  return {s with tasks := resumed,started := s.started ++ [v]}

def action (p : Plan) (v : Vertex) (s : State) : Option State := do
  let c := s.cell v
  if c.pending > 0 || (p.get v).action != .empty then
    let t := {(s.put v {c with order := some s.nextOrder}) with nextOrder := s.nextOrder+1}
    if c.pending = 0 then launch v t else pure t
  else pure s

end JsProof.Test262.DynamicCycle

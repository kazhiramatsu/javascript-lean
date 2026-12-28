import Test262AsyncOptionalAwaitIterator

/-!
Promise IDs 0 and 2 denote the async function result and the
unobserved promise returned to asyncTest by then. ID 1 is the promise
returned by the synchronous first next call. Later calls use fresh
IDs. Object IDs are separate. The harness handlers call $DONE() or
$DONE(error), so an assertion error is handled but never accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalAwait
open GeneratorMeta (key num flag Store)
open AsyncEdge (Driver Op Total Drains Transition World)

structure Data where
  cursor : Nat := 0
  count : Nat := 0
  heap : Store
  compared : List (Nat × Nat) := []
  reports : List (List Async.Value) := []

inductive Tag where
  | resume (reply : Reply)
  | report

abbrev State := Async.State Tag

abbrev Snapshot := World Tag Data

def token (i : Nat) := Async.Outcome.fulfilled (.object (5+i))

def block (id i : Nat) (r : Reply) : List (AsyncEdge.Op Tag) :=
  [.alloc,.settle id (token i),.on id (.resume r)]

def request (p : Program) (id : Nat) (d : Data) : Option (Data × List (AsyncEdge.Op Tag)) := do
  let (r,h) ← pull p.limit d.cursor d.heap
  pure ({d with heap := h},block id d.cursor r)

def beginLoop (p : Program) : Option (Data × List (AsyncEdge.Op Tag)) := do
  let h ← enter
  let (d,ops) ← request p 1 {heap := h}
  pure (d,.alloc :: (ops ++ [.alloc,.on 0 .report]))

def asserted (expected count : Nat) : Async.Outcome :=
  if expected = count then Async.unitResult else .rejected (.testError 0)

def reported : Async.Outcome → List Async.Value
  | .fulfilled _ => []
  | .rejected error => [error]

def resume (p : Program) (id : Nat) (d : Data) (r : Reply) : Option (Data × List (AsyncEdge.Op Tag)) := do
  match ← inspect r with
  | some v =>
    guard (v = num d.cursor)
    request p id {d with cursor := d.cursor+1,count := d.count+d.cursor}
  | none =>
    pure ({d with compared := d.compared ++ [(p.expected,d.count)]},
      [.settle 0 (asserted p.expected d.count)])

def react (p : Program) (id : Nat) (d : Data) : Async.Job Tag → Option (Data × List (AsyncEdge.Op Tag))
  | (.resume r,out) => do
    guard (out = token d.cursor)
    resume p id d r
  | (.report,out) => some ({d with reports := d.reports ++ [reported out]},[.settle 2 Async.unitResult])

def accept (d : Data) := decide (d.reports = [[]])

def driver (p : Program) : Driver Tag Data := ⟨beginLoop p,react p,accept⟩

def complete (p : Program) : Data :=
  {cursor := p.limit, count := partialSum p.limit, heap := space p.limit,
   compared := [(p.expected,partialSum p.limit)]}

def final (p : Program) : Data :=
  {complete p with reports := [reported (asserted p.expected (partialSum p.limit))]}

def atPull (p : Program) (i : Nat) : Reply × Store :=
  if i < p.limit then (.datum i,space (i+1)) else (.last,space i)

def pending (p : Program) (i : Nat) : Data :=
  {cursor := i,count := partialSum i,heap := (atPull p i).2}

def waiting (p : Program) (i : Nat) : Async.Job Tag :=
  (.resume (atPull p i).1,token i)

theorem at_pull {p : Program} {i : Nat} (le : i ≤ p.limit) :
    pull p.limit i (space i) = some (atPull p i) := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [atPull,ite_eq_right (Nat.lt_irrefl _)]
    exact pull_end _
  · rw [atPull,ite_eq_left lt]
    exact pull_more lt

theorem requested {p : Program} {i : Nat} (le : i ≤ p.limit) (id : Nat) :
    request p id {cursor := i,count := partialSum i,heap := space i} =
      some (pending p i,block id i (atPull p i).1) := by
  unfold request
  dsimp only
  rw [at_pull le]
  rfl

theorem progressed {p : Program} {i : Nat} (lt : i < p.limit) (id : Nat) :
    react p id (pending p i) (waiting p i) =
      some (pending p (i+1),block id (i+1) (atPull p (i+1)).1) := by
  rw [waiting,pending,atPull,ite_eq_left lt]
  unfold react
  dsimp only
  rw [AsyncEdge.allowed (q := token i = token i) rfl]
  change resume p id {cursor := i,count := partialSum i,heap := space (i+1)} (.datum i) = _
  rw [resume,read_reply]
  dsimp only [Option.bind,Bind.bind]
  rw [AsyncEdge.allowed rfl]
  exact requested lt id

theorem compared (p : Program) (id : Nat) :
    react p id (pending p p.limit) (waiting p p.limit) =
      some (complete p,[.settle 0 (asserted p.expected (partialSum p.limit))]) := by
  rw [waiting,pending,atPull,ite_eq_right (Nat.lt_irrefl _)]
  unfold react
  dsimp only
  rw [AsyncEdge.allowed (q := token p.limit = token p.limit) rfl]
  rfl

end JsProof.Test262.OptionalAwait

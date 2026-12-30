import Test262AwaitOrderPatch

/-!
Trigger result 0, first operand 1 and two handler promises 2 and 3. The independent executor uses promise 4 and the next consecutive ids. Later awaits take a fresh id when reached. Only the reactions engine removes a job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitOrder
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open AwaitReaction (numeric receiver resolve suspend dispatch)
open AwaitReaction.Deferred (Batch Driver Execution)

inductive Tag where
  | callThen (id : Nat) (fn : AwaitReaction.Handler)
  | resume (labels : List Text)
  | other (id : Nat) (text : Text)
  | verify
  | done
  deriving Repr, DecidableEq

abbrev Job := Async.Job Tag
abbrev Ops := List (Batch Tag)

def event : Job → Event
  | (.callThen ..,_) => .callThen
  | (.resume ..,_) => .resume
  | (.other ..,_) => .other
  | (.verify,_) => .verify
  | (.done,_) => .done

structure Data where
  actual : List Text
  wanted : List Text
  calls : Nat := 0
  compared : List (List Text × List Text) := []
  counts : List (Nat × Nat) := []
  reports : List (List Async.Value) := []
  path : List Event := []
  deriving Repr, DecidableEq

abbrev State := World Tag Data
abbrev Task := Option (Data × Ops)

def register (source : Nat) : List Text → List (AsyncEdge.Op Tag)
  | [] => []
  | s::ss => .alloc :: .on source (.other (source+1) s) :: register (source+1) ss

def initial : Mode → Option (List Text)
  | .synchronous n label => do return [← encode label n]
  | _ => some []

def begin (p : Program) : Ops :=
  .sync [.alloc] :: suspend 1 .callThen (.resume p.mode.labels) p.mode.request ++
    [.sync ([.alloc,.on 0 .verify,.alloc,.on 2 .done,.alloc,.settle 4 unitResult] ++
      register 4 p.reactions)]

def start (p : Program) : Task := do
  let wanted ← expected p.mode p.wanted
  let before ← initial p.mode
  pure ({actual := before ++ [p.firstPromise], wanted},begin p)

def nextWait (id : Nat) (d : Data) (tail : List Text) : Data × Ops :=
  match tail with
  | [] => (d,[.sync [.settle 0 unitResult]])
  | _::_ => (d,suspend id .callThen (.resume tail) (.ordinary (.callable .increment)))

def continueAt (id : Nat) (d : Data) (v : Async.Value) (ls : List Text) : Mode → Task
  | .synchronous .. => do
    guard (ls = [] ∧ v = .scalar .undef)
    pure (nextWait id d [])
  | .patched n _ => do
    let [label] := ls | none
    guard (v = numeric n)
    let message ← encode label n
    pure (nextWait id {d with actual := d.actual ++ [message]} [])
  | .counter .. => do
    let label::later := ls | none
    guard (v = numeric d.calls)
    let message ← encode label d.calls
    pure (nextWait id {d with actual := d.actual ++ [message]} later)

def failed : Async.Outcome := .rejected (.testError 0)

def verify (p : Program) (d : Data) : Data × Ops :=
  let checked := {d with compared := d.compared ++ [(d.actual,d.wanted)]}
  if d.actual = d.wanted then
    match p.count with
    | none => (checked,[.sync [.settle 2 unitResult]])
    | some n =>
      ({checked with counts := d.counts ++ [(d.calls,n)]},
       [.sync [.settle 2 (if d.calls = n then unitResult else failed)]])
  else (checked,[.sync [.settle 2 failed]])

def act (p : Program) (fresh : Nat) (d : Data) : Job → Task
  | (.callThen i .increment,.fulfilled x) => do
    guard (d.calls < 999999)
    let r ← dispatch i d.calls .increment x
    pure ({d with calls := d.calls+1},[.sync [.settle i r]])
  | (.resume labels,.fulfilled x) => continueAt fresh d x labels p.mode
  | (.other i t,.fulfilled (.scalar .undef)) =>
    some ({d with actual := d.actual ++ [t]},[.sync [.settle i unitResult]])
  | (.verify,.fulfilled (.scalar .undef)) => some (verify p d)
  | (.verify,.rejected e) => some (d,[.sync [.settle 2 (.rejected e)]])
  | (.done,.fulfilled v) | (.done,.rejected v) =>
    some ({d with reports := d.reports ++ [[v]]},[.sync [.settle 3 unitResult]])
  | _ => none

def react (p : Program) (fresh : Nat) (d : Data) (j : Job) : Task := do
  let (t,ops) ← act p fresh d j
  pure ({t with path := d.path ++ [event j]},ops)

def counts : Mode → List (Nat × Nat)
  | .synchronous .. => []
  | m => [(m.calls,m.calls)]

def fulfilled (s : Async.State K) : Nat → Bool
  | 0 => true
  | n+1 => match s.lookup n with
    | some (.settled (.fulfilled _)) => fulfilled s n
    | _ => false

def accept (p : Program) (w : State) :=
  let d := w.data
  decide (p.reactions.length = p.mode.capacity ∧ d.path = p.mode.events ∧
    d.calls = p.mode.calls ∧ d.compared = [(d.actual,d.wanted)] ∧
    d.actual = d.wanted ∧ d.actual.length ≤ Arrays.maxLength ∧
    d.counts = counts p.mode ∧ d.reports = [[.scalar .undef]] ∧
    expected p.mode p.wanted = some d.wanted ∧
    fulfilled w.tasks w.tasks.fresh = true)

def driver (p : Program) : Driver Tag Data := ⟨start p,react p,accept p⟩

def approved (p : Program) := (driver p).check p.mode.events.length

end JsProof.Test262.AwaitOrder

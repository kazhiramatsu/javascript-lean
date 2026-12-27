import Test262AsyncHeadRead

/-!
A synchronous array is adapted to the async-iterator protocol. Each
pull, including exhaustion, allocates the adapter promise and the
native wrapper for the ordinary element. The unwrap reaction allocates
the iterator result, and await resumes the function in a distinct job.
The first pull issues before the two explicit .then calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open AsyncEdge (Driver value)
open Async (Outcome unitResult)

inductive Tag where
  | unwrap (id : Nat) (item : Option Nat)
  | resume (id : Nat) (item : Option Nat)
  | inspect
  | notify

abbrev Job := Async.Job Tag

inductive Phase where
  | wrapping (adapter : Nat)
  | resuming (adapter : Nat)
  | checking
  | notifying (r : Outcome)
  | reported (v : Async.Value)
  deriving DecidableEq

structure Cursor where
  phase : Phase
  todo : List Nat
  written : List Nat := []
  slot : Option Nat := none

abbrev World := AsyncEdge.World Tag Cursor
abbrev Action := Option (Cursor × List (AsyncEdge.Op Tag))

def pull (id : Nat) (item : Option Nat) : List (AsyncEdge.Op Tag) :=
  [.alloc,.alloc,.settle (id+1) (.fulfilled (value item)),
    .on (id+1) (.unwrap id item),.on id (.resume id item)]

def launch (p : Program) : Action :=
  let before : List (AsyncEdge.Op Tag) := [.alloc]
  let after : List (AsyncEdge.Op Tag) := [.alloc,.on 0 .inspect,.alloc,.on 3 .notify]
  some (⟨.wrapping 1,p.values,[],none⟩,before ++ pull 1 p.values.head? ++ after)

def ready (id : Nat) := Outcome.fulfilled (.object id)

def unwrap (s : Cursor) (id : Nat) (item : Option Nat) (r : Outcome) :
    Action := do
  guard (s.phase = .wrapping id ∧ item = s.todo.head? ∧ r = .fulfilled (value item))
  return ({s with phase := .resuming id},[.settle id (ready id)])

def resume (fresh : Nat) (s : Cursor) (id : Nat) (item : Option Nat) (r : Outcome) :
    Action := do
  guard (s.phase = .resuming id ∧ item = s.todo.head? ∧ r = ready id)
  match s.todo with
  | [] => return ({s with phase := .checking},[.settle 0 unitResult])
  | n :: ns =>
    return (⟨.wrapping fresh,ns,s.written ++ [n],some n⟩, pull fresh ns.head?)

def assertion (p : Program) (actual : Option Nat) : Outcome :=
  if (value actual).same (value p.expected) then unitResult else .rejected (.testError 0)

def inspect (p : Program) (s : Cursor) (r : Outcome) : Action := do
  guard (s.phase = .checking ∧ r = unitResult)
  let out := assertion p s.slot
  return ({s with phase := .notifying out},[.settle 3 out])

def payload : Outcome → Async.Value
  | .fulfilled v | .rejected v => v

def notify (s : Cursor) (r : Outcome) : Action := do
  guard (s.phase = .notifying r)
  return ({s with phase := .reported (payload r)},[.settle 4 unitResult])

def dispatch (p : Program) (fresh : Nat) (s : Cursor) : Job → Action
  | (.unwrap id item,r) => unwrap s id item r
  | (.resume id item,r) => resume fresh s id item r
  | (.inspect,r) => inspect p s r
  | (.notify,r) => notify s r

def Program.driver (p : Program) : Driver Tag Cursor :=
  ⟨launch p,dispatch p,fun s => decide (s.phase = .reported Async.undef)⟩

def Program.budget (p : Program) := p.values.length * 2 + 4

def Program.check (p : Program) := p.driver.check p.budget

end JsProof.Test262.AsyncHead

import Test262DynamicOptionPair

/-!
One chain of Promise.all followed by an async handler, two sequential dynamic imports, promise adoption and an optional $DONE observer. An unobserved failing chain retains a host rejection. A host reply is the successful namespace publication after loader completion. Job traces are projected onto the single chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open ModuleImportSpace (namespaceValue result)
open ModuleDynamic (returned)
open DynamicOption.Load.Pair (Slots arrayValue)
open Async (Outcome)

inductive Job where
  | collect (right : Bool)
  | launch
  | resume (second : Bool)
  | adopt
  | forward
  | done
  deriving Repr, DecidableEq

abbrev Engine := Async.State Job

structure Batch where
  e : Engine
  slots : Slots := {}
  order : List Bool := []
  deriving Repr

-- Imports 0 and 1, aggregate 2, ignored then results 3 and 4,
-- chained promise 5 and an optional observer result 6.
def start (observe : Bool) : Option Engine := do
  let e : Engine := {}
  let e ← e.alloc.alloc.alloc.alloc.subscribe 0 (.collect false)
  let e ← e.alloc.subscribe 1 (.collect true)
  let e ← e.alloc.subscribe 2 .launch
  if observe then e.alloc.subscribe 5 .done else pure e

def collect (b : Batch) : Option Batch := do
  let (.collect right,.fulfilled x) :: rest := b.e.queue | none
  let e := {b.e with queue := rest}
  let s ← b.slots.insert right x
  let e ← if s.complete.isSome then e.settle 2 arrayValue else pure e
  let e ← e.settle (if right then 4 else 3) returned
  return ⟨e,s,b.order ++ [right]⟩

def paired (observe reverse together : Bool) : Option Batch := do
  let e ← start observe
  let e ← e.settle (if reverse then 1 else 0) namespaceValue
  let id := if reverse then 0 else 1
  let b ← if together then do
      let e ← e.settle id namespaceValue
      collect ⟨e,{},[]⟩
    else do
      let b ← collect ⟨e,{},[]⟩
      let e ← b.e.settle id namespaceValue
      pure {b with e}
  collect b

def inner (observe : Bool) : Nat := if observe then 7 else 6

structure Joined (observe reverse : Bool) (b : Batch) : Prop where
  history : b.order = [reverse,!reverse]
  values : b.slots.complete = some (.object 0,.object 0)
  first : b.e.lookup 0 = some (.settled namespaceValue)
  last : b.e.lookup 1 = some (.settled namespaceValue)
  array : b.e.lookup 2 = some (.settled arrayValue)
  one : b.e.lookup 3 = some (.settled returned)
  two : b.e.lookup 4 = some (.settled returned)
  chain : b.e.lookup 5 = some (.pending (if observe then [.done] else []))
  launch : b.e.queue = [(.launch,arrayValue)]
  count : b.e.fresh = inner observe
  clean : b.e.unhandled = []

theorem joined (observe reverse together : Bool) :
    ∃ b, paired observe reverse together = some b ∧ Joined observe reverse b := by
  cases observe <;> cases reverse <;> cases together <;>
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

-- The async handler starts synchronously, subscribes to import #3
-- and returns its inner promise. Resolving the chained result with
-- that promise queues a thenable job whose argument is the promise.
def launch (b : Batch) : Option Engine := do
  let [(.launch,v)] := b.e.queue | none
  guard (v = arrayValue)
  let e := {b.e with queue := []}
  let i := e.fresh
  let e ← e.alloc.alloc.subscribe (i+1) (.resume false)
  return {e with queue := e.queue ++ [(.adopt,.fulfilled (.promise i))]}

def adopt (e : Engine) : Option Engine := do
  let (.adopt,.fulfilled (.promise i)) :: rest := e.queue | none
  let e := {e with queue := rest}
  e.alloc.subscribe i .forward

-- Either first-await publication can be projected before the adoption
-- job, or the job runs first. Resumption follows adoption in both cases.
def waiting (i : Nat) (early : Bool) (e : Engine) : Option Engine := do
  if early then adopt (← e.settle (i+1) namespaceValue)
  else (← adopt e).settle (i+1) namespaceValue

def resumeFirst (e : Engine) : Option Engine := do
  let [(.resume false,v)] := e.queue | none
  guard (v = namespaceValue)
  let e := {e with queue := []}
  e.alloc.subscribe e.fresh (.resume true)

def resumeSecond (i : Nat) (e : Engine) (passed : Bool) : Option Engine := do
  let e ← e.settle (i+3) namespaceValue
  let [(.resume true,v)] := e.queue | none
  guard (v = namespaceValue)
  {e with queue := []}.settle i (result passed)

def forward (i : Nat) (e : Engine) : Option Engine := do
  let [(.forward,r)] := e.queue | none
  let e ← {e with queue := []}.settle 5 r
  e.settle (i+2) returned

structure Report where
  state : Engine
  notices : List Outcome
  deriving Repr

def finish (observe : Bool) (e : Engine) : Option Report := do
  if observe then
    let [(.done,r)] := e.queue | none
    return ⟨← {e with queue := []}.settle 6 returned,[r]⟩
  else
    guard e.queue.isEmpty
    return ⟨e,[]⟩

def proceed (observe early passed : Bool) (b : Batch) : Option Report := do
  let i := inner observe
  let e ← waiting i early (← launch b)
  let e ← resumeFirst e
  let e ← resumeSecond i e passed
  finish observe (← forward i e)

end JsProof.Test262.DynamicOnce

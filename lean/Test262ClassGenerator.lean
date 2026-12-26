import Test262ClassCall

/- The next-only, synchronous generator fragment of ECMA-262 (2025)
   27.5.3.1–3 and 27.5.3.6. No arguments are sent back to yield and
   there are no user-defined iterators, return/throw requests or finally
   clauses. A method's lexical owner and receiver survive every yield. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Generators
open Values Objects

structure Result where
  value : Datum
  done : Bool
  deriving Repr, DecidableEq

def Result.project (r : Result) : Projection → Datum
  | .value => r.value
  | .done => .flag r.done

abbrev Returned := Outcome Memory Result

def status (h : Store) (id : ObjectId) : Option IteratorState := lookup id h.extra.states

def transition (h : Store) (id : ObjectId) (state : IteratorState) : Store :=
  {h with extra := {h.extra with states := (id,state)::h.extra.states}}

def allocate (h : Store) (a : Activation) : ObjectId × Store :=
  let (id,next) := h.allocate {}
  (id,transition next id (.suspendedStart a))

-- Invocation only resolves the ordinary method and creates an iterator.
-- None of the generator body, even its first effect, runs at this point.
def start (h : Store) (i : Invocation) : Option (ObjectId × Store) := do
  let source ← bound h i.source
  let functionId ← publicMethod h source i.method
  let (owner,body) ← lookup functionId h.extra.generators
  let receiver ← match i.receiver with
    | none => some source
    | some r => bound h r
  return allocate h ⟨owner,receiver,i.arg,body⟩

def bindName (h : Store) (name : String) (i : Invocation) : Option Store := do
  let (id,next) ← start h i
  return {next with extra := {next.extra with iterators := (name,id)::next.extra.iterators}}

def resolve (h : Store) : Iteration → Option (ObjectId × Store)
  | .named name => do
    let id ← lookup name h.extra.iterators
    return (id,h)
  | .direct i => start h i

def frame (a : Activation) : Frame := ⟨a.owner,a.receiver,a.arg⟩

def splitBody (a : Activation) : Body × Option Activation :=
  match a.body.yields with
  | [] => (a.body.finish,none)
  | b::rest => (b,some {a with body := {a.body with yields := rest}})

def finish (id : ObjectId) (rest : Option Activation) (out : Computed) : Returned :=
  match out.1 with
  | .typeError => (.typeError,transition out.2 id .completed)
  | .throwValue v => (.throwValue v,transition out.2 id .completed)
  | .normal v =>
    match rest with
    | some continuation => (.normal ⟨v,false⟩,transition out.2 id (.suspendedYield continuation))
    | none => (.normal ⟨v,true⟩,transition out.2 id .completed)

def execute (f : Apply) (h : Store) (id : ObjectId) (a : Activation) : Option Returned := do
  let (body,rest) := splitBody a
  let out ← bodyRun f (transition h id .executing) (frame a) body
  return finish id rest out

def next (f : Apply) (h : Store) (id : ObjectId) : Option Returned :=
  match status h id with
  | none => none
  | some .executing => some (.typeError,h)
  | some .completed => some (.normal ⟨.undef,true⟩,h)
  | some (.suspendedStart a) | some (.suspendedYield a) => execute f h id a

def resume (f : Apply) (h : Store) (source : Iteration) : Option Returned := do
  let (id,ready) ← resolve h source
  next f ready id

theorem status_transition (h : Store) (id : ObjectId) (state : IteratorState) :
    status (transition h id state) id = some state := by
  simp only [status,transition,lookup,ite_true]

theorem status_other (h : Store) {i j : ObjectId} (distinct : j ≠ i) (state : IteratorState) :
    status (transition h i state) j = status h j := by
  simp only [status,transition,lookup,ite_eq_right distinct]

theorem suspended_start (h : Store) (a : Activation) :
    h.node (allocate h a).1 = none ∧
    status (allocate h a).2 (allocate h a).1 = some (.suspendedStart a) ∧
    (allocate h a).2.extra.cell = h.extra.cell ∧
    (∀ address, findSlot (allocate h a).2 address = findSlot h address) :=
  ⟨Heap.allocate_fresh h {},status_transition _ _ _,rfl,fun _ => rfl⟩

theorem reentrant (f : Apply) (h : Store) (id : ObjectId) :
    next f (transition h id .executing) id = some (.typeError,transition h id .executing) := by
  rw [next,status_transition]

theorem exhausted (f : Apply) (h : Store) (id : ObjectId) :
    next f (transition h id .completed) id =
      some (.normal ⟨.undef,true⟩,transition h id .completed) := by
  rw [next,status_transition]

end JsProof.Test262.Classes.Generators

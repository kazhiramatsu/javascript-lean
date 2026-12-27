import Test262TlaWorld

/-!
ECMA-262 §§14.7.5, 27.1.6. For a pristine singleton array, for-in yields
the only enumerable key. A synchronous iterator yields the element itself.
An async-from-sync iterator unwraps the value before resolving next().
There is no second next() on the terminal break or an abrupt exit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait

abbrev Answer := Option (Outcome × World)

-- Register both reactions before taking the first job. The result
-- capability stays pending until the unwrap reaction has run.
def parkNext (c : Clock) (v : V) : Option (Nat × Clock) := do
  guard c.engine.queue.isEmpty
  let output := c.engine.fresh
  let (id,s) ← resolve c.engine.alloc v
  let s ← s.subscribe id .unwrap
  let engine ← s.subscribe output .next
  return (output,{c with engine})

def packageResult (w : World) : Outcome → Outcome × World
  | .rejected reason => (.rejected reason,w)
  | .fulfilled v =>
    let (obj,w) := w.ref (.iteratorResult v false)
    (.fulfilled obj,w)

def unwrap (w : World) (output : Nat) : Answer := do
  let (r,c) ← resume w.clock .unwrap
  let (wrapped,w) := packageResult {w with clock := c} r
  let engine ← w.clock.engine.settle output wrapped
  let (next,c) ← resume {w.clock with engine} .next
  let w := {w with clock := c}
  match next with
  | .rejected _ => return (next,w)
  | .fulfilled obj =>
    let .iteratorResult v false ← w.atRef obj | none
    return (.fulfilled v,w)

def first (w : World) (v : V) : Iteration → Answer
  | .keys => some (.fulfilled (.scalar (.text [48])),w)
  | .values => some (.fulfilled v,w)
  | .asynchronous => do
    let (output,clock) ← parkNext w.clock v
    unwrap {w with clock} output

-- ArrayIteratorPrototype has no return method here. Its async wrapper
-- has one. It returns a promise for a fresh done result. Await that
-- promise even when the body has thrown.
def close (w : World) (old : Outcome) : Iteration → Answer
  | .keys | .values => some (old,w)
  | .asynchronous => do
    let (obj,w) := w.ref (.iteratorResult undef true)
    let (id,engine) ← issued w.clock.engine (.fulfilled obj)
    let (.fulfilled result,c) ← wait {w.clock with engine} .close (.promise id) | none
    let .iteratorResult _ true ← w.atRef result | none
    return (old,{w with clock := c})

def scopeExit (localName : Option String) (answer : Answer) : Answer := do
  let (r,w) ← answer
  if localName.isSome then return (r,← w.exit)
  return (r,w)

def inner (w : World) : LoopHead → V → Option World
  | .lexical x, v => some (w.enter x (some v))
  | .ref x, v | .variable x, v => w.bind false x v

def temporary : LoopHead → Option String
  | .lexical x => some x
  | _ => none

def element (w : World) (head : LoopHead) (source : Expr) : Answer :=
  match head with
  | .lexical x => scopeExit (some x) (evaluate (w.enter x none) source)
  | _ => evaluate w source

def iterate (runBody : World → Answer) (w : World) (k : Iteration)
    (head : LoopHead) (source : Expr) : Answer := do
  let (r,w) ← element w head source
  let .fulfilled item := r | return (r,w)
  let (_,w) := w.ref (.fresh .array)
  let (step,w) ← first w item k
  let .fulfilled v := step | return (step,w)
  let w ← inner w head v
  let (result,w) ← scopeExit (temporary head) (runBody w)
  close w result k

end JsProof.Test262.ModuleAwait

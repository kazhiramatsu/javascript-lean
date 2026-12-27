import Test262DynamicStreamsLoad
import Test262AsyncGeneratorRequestsBuffer

/-!
Support three paths. A for-await loop wraps a synchronous array iterator. A direct yield awaits its promise. The explicit yield-await path first awaits the import and then awaits the non-thenable namespace for yield. Every rejection propagates the original thrown string. Iterator results, namespace objects and client promises occupy separate slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Values
open Async (Outcome)
open AsyncGeneratorQueue (Response)
open DynamicActive.Intrinsic (noGetter key)

inductive Source where
  | first | second | bad
  deriving Repr, DecidableEq

def Source.path (p : Paths) : Source → Text
  | .first => p.first
  | .second => p.second
  | .bad => p.last

-- Ordinary records have stable namespace identities 0 and 1. The
-- failed record publishes its original abrupt completion each time.
def Source.loaded (x : Results) : Source → Outcome
  | .first => .fulfilled (.object 0)
  | .second => .fulfilled (.object 1)
  | .bad => .rejected x.error

def field (x : Results) : Async.Value → Option Datum
  | .object 0 => some x.first
  | .object 1 => some x.second
  | _ => none

def iterators : Objects.Heap Unit :=
  ⟨[{prototype := some 1},{prototype := some 2},{prototype := some 3},{}],()⟩

-- Array iterator, ArrayIteratorPrototype, IteratorPrototype and
-- Object.prototype. None exposes a return method in a pristine realm.
def close (e : Async.Value) : Option Outcome := do
  let (.normal (.primitive .undef),_) ← Objects.get noGetter iterators 0
    (key "return") (.object 0) 4 | none
  return .rejected e

theorem closed (e : Async.Value) :
    Objects.Get noGetter iterators 0 (key "return") (.object 0) 4
      (.normal (.primitive .undef),iterators) ∧ close e = some (.rejected e) :=
  ⟨Objects.get_iff.mpr rfl,rfl⟩

structure Wrapped where
  value : Option Async.Value
  outcome : Outcome
  closing : Bool
  deriving Repr

-- The iterator result for a successful pull retains the namespace.
-- A rejection calls IteratorClose on the underlying sync iterator
-- before rejecting the adapter promise. No subsequent loop body runs.
def unwrap (index : Nat) : Outcome → Option Wrapped
  | .fulfilled v => some ⟨some v,.fulfilled (.object (10+index)),false⟩
  | .rejected e => do return ⟨none,← close e,true⟩

structure Pulled where
  reply : Outcome
  closing : Bool
  deriving Repr

def pull (index : Nat) (r : Outcome) (early : Bool) : Option Pulled := do
  let adapter ← unwrap index (← awaitResult .unwrap early r)
  match ← awaitResult .iterate false adapter.outcome with
  | .fulfilled (.object id) =>
    guard (id = 10+index)
    return ⟨.fulfilled (← adapter.value),adapter.closing⟩
  | .rejected e => return ⟨.rejected e,adapter.closing⟩
  | _ => none

theorem pull_normal (i : Nat) (v : Async.Value) (early : Bool)
    (ok : (Outcome.fulfilled v).supported = true) :
    pull i (.fulfilled v) early = some ⟨.fulfilled v,false⟩ := by
  unfold pull
  refine Objects.Assign.bind_some_iff.mpr ⟨_,awaited ok _ _,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,awaited (r := .fulfilled (.object (10+i))) rfl _ _,?_⟩
  dsimp only
  rw [guard,ite_eq_left rfl]; rfl

theorem pull_rejected (i : Nat) (e : Async.Value) (early : Bool) :
    pull i (.rejected e) early = some ⟨.rejected e,true⟩ := by
  unfold pull
  refine Objects.Assign.bind_some_iff.mpr ⟨_,awaited (r := .rejected e) rfl _ _,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
  exact Objects.Assign.bind_some_iff.mpr ⟨_,awaited (r := .rejected e) rfl _ _,rfl⟩

inductive Producer where
  | loop
  | direct
  | explicit
  deriving Repr, DecidableEq

def input (mode : Producer) (index : Nat) (early : Bool) (r : Outcome) : Option Pulled := do
  match mode with
  | .loop => pull index r early
  | .direct => pure ⟨← awaitResult .yieldValue early r,false⟩
  | .explicit => pure ⟨← awaitResult .iterate early r,false⟩

def finishYield (x : Results) (mode : Producer) : Outcome → Option Response
  | .rejected e => some (.reject e)
  | .fulfilled namespaceValue => do
    let r ← match mode with
      | .direct => pure (.fulfilled namespaceValue)
      | .explicit => awaitResult .yieldValue true (.fulfilled namespaceValue)
      | .loop => awaitResult .yieldValue true (.fulfilled (.scalar (← field x namespaceValue)))
    let .fulfilled v := r | none
    return .item v false

def produce (x : Results) (mode : Producer) (index : Nat) (early : Bool) (src : Source) :=
  do
    let pulled ← input mode index early (src.loaded x)
    return (← finishYield x mode pulled.reply,pulled.closing)

def item (mode : Producer) (i : Nat) (v : Datum) : Response :=
  .item (if mode = .loop then .scalar v else .object i) false

def expected (x : Results) (mode : Producer) : Source → Response
  | .first => item mode 0 x.first
  | .second => item mode 1 x.second
  | .bad => .reject x.error

theorem produced (x : Results) (mode : Producer) (index : Nat) (early : Bool) (src : Source) :
    produce x mode index early src =
      some (expected x mode src,decide (mode = .loop ∧ src = .bad)) := by
  cases mode with
  | loop =>
    cases src <;> unfold produce <;>
      first
      | refine Objects.Assign.bind_some_iff.mpr ⟨_,pull_normal index (.object 0) early rfl,rfl⟩
      | refine Objects.Assign.bind_some_iff.mpr ⟨_,pull_normal index (.object 1) early rfl,rfl⟩
      | exact Objects.Assign.bind_some_iff.mpr ⟨_,pull_rejected index x.error early,rfl⟩
  | direct | explicit => cases src <;> cases early <;> rfl

end JsProof.Test262.DynamicStreams

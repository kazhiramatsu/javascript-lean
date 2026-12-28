import Test262OptionalAccess
import Test262AsyncEdgeComplete
import NumberOrder

/-!
Optional access on the non-null outer object, then a direct
well-known @@asyncIterator method and a cached next method. Object
slots 2 through 4 are reserved until the method creates its iterator.
Each iteration uses the same receiver for the comparison and postfix
read/strict write. A distinct fresh result is projected into a local
heap because no result object escapes its Await continuation.
Only ordinary data properties on pristine prototypes are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalAwait
open GeneratorMeta (key num flag Store)
open AsyncEdge (Driver Op Total Drains Transition World)

structure Program where
  limit : Nat
  expected : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def partialSum : Nat → Nat
  | 0 => 0
  | n+1 => partialSum n + n

def inert : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def method := Objects.Key.symbol 1

def space (i : Nat) : Store := ⟨[
    {properties := [(key "iterable",.fresh (.object 1))]},
    {properties := [(method,.fresh (.object 3))]},
    {properties := [(key "i",.fresh (num i)),(key "next",.fresh (.object 4))]}, {}, {}],()⟩

def enter : Option Store := do
  let (.normal base,s) ← Optional.field inert (space 0) (.object 0) (key "iterable") 1 | none
  let .object id := base | none
  let (.normal (.object 3),s) ← Objects.get inert s id method base 1 | none
  let (.normal (.object 4),s) ← Objects.get inert s 2 (key "next") (.object 2) 1 | none
  pure s

theorem entered : enter = some (space 0) := rfl

def read (h : Store) (i : Nat) : Bool :=
  decide (Objects.get inert h 2 (key "i") (.object 2) 1 = some (.normal (num i),h))

def advance (h : Store) (i : Nat) : Option Store := do
  guard (read h i)
  let (.normal _,s) ← Objects.strictSet inert h 2 (key "i") (num (i+1)) (.object 2) 1 | none
  pure s

theorem read_current (i : Nat) : read (space i) i = true := decide_eq_true rfl

theorem advanced (i : Nat) : advance (space i) i = some (space (i+1)) := by
  rw [advance,read_current]
  rfl

inductive Reply where
  | datum (i : Nat)
  | last
  deriving DecidableEq

def result : Reply → Objects.Object
  | .datum i => {properties := [(key "value",.fresh (num i)),(key "done",.fresh (flag false))]}
  | .last => {properties := [(key "done",.fresh (flag true))]}

def inspect (r : Reply) : Option (Option Objects.Value) := do
  let h : Store := ⟨[result r],()⟩
  let (.normal (.primitive (.flag done)),h) ← Objects.get inert h 0 (key "done") (.object 0) 1
    | none
  if done then pure none else do
    let (.normal v,_) ← Objects.get inert h 0 (key "value") (.object 0) 1 | none
    pure (some v)

theorem read_reply (i : Nat) : inspect (.datum i) = some (some (num i)) := rfl

theorem done_reply : inspect .last = some none ∧ (result .last).own (key "value") = none :=
  ⟨rfl,rfl⟩

def pull (limit i : Nat) (h : Store) : Option (Reply × Store) := do
  guard (read h i)
  if i < limit then pure (.datum i,← advance h i) else pure (.last,h)

theorem pull_more {limit i : Nat} (lt : i < limit) :
    pull limit i (space i) = some (.datum i,space (i+1)) := by
  rw [pull,read_current]
  change (if i < limit then _ else _) = _
  rw [ite_eq_left lt,advanced]
  rfl

theorem pull_end (limit : Nat) :
    pull limit limit (space limit) = some (.last,space limit) := by
  rw [pull,read_current]
  change (if limit < limit then _ else _) = _
  rw [ite_eq_right (Nat.lt_irrefl _)]
  rfl

end JsProof.Test262.OptionalAwait

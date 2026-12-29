import Test262MathSumIteratorGenerator
import ObjectIteratorMoves

/-!
In the projection to iterator-related keys, assignment to the array creates an own method over a writable prototype property. Index zero and length survive. The ordinary generator call reaches the identity method, while the override constructs a fresh generator with the array as its receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumIterator
open JsProof.Values JsProof.Objects
open Generator (Phase Located Resumed)
open MathSum (State Fold Rounded Summed box)

open Iteration (operations)
open Keyed.Constructor (nextKey)

def iteratorKey : Key := .symbol 0

def arrayPrototype : Object :=
  { prototype := some 0, properties := [(iteratorKey,.data (.object 2) true false true)] }

def generatorPrototype : Object :=
  { prototype := some 5, properties := [(nextKey,.data (.object 6) true false true)] }

def iteratorPrototype : Object :=
  { prototype := some 0, properties := [(iteratorKey,.data (.object 7) true false true)] }

/-- #0 Object.prototype, #1 Array.prototype, #2 array-values function,
    #3 gen, #4 generator prototype, #5 iterator prototype, #6 next, #7 identity. -/
def base : Memory :=
  ⟨[{},arrayPrototype,{},{},generatorPrototype,iteratorPrototype,{},{}],⟨.completed,[]⟩⟩

def generate (h : Memory) (xs : List Number) :=
  (set h .suspendedStart xs).allocate {prototype := some 4}

def singleton (v : Number) := Arrays.build (some 1) 1 [some (box v)]

def original (v : Number) := (base.allocate (singleton v)).2

def overridden (v : Number) :=
  (original v).setNode 8 ((singleton v).put iteratorKey (.fresh (.object 3)))

theorem assigned (v : Number) (calls : Calls Cell) :
    Get calls (original v) 8 iteratorKey (.object 8) 2 (.normal (.object 2),original v) ∧
    Objects.Set calls (original v) 8 iteratorKey (.object 3) (.object 8) 2
      (.normal true,overridden v) ∧
    Get calls (overridden v) 8 iteratorKey (.object 8) 1 (.normal (.object 3),overridden v) ∧
    Get calls (overridden v) 8 (Assign.indexKey 0) (.object 8) 1 (.normal (box v),overridden v) ∧
    Get calls (overridden v) 8 Assign.lengthKey (.object 8) 1
      (.normal (.primitive (.number (.ofNat 1))),overridden v) :=
  ⟨get_iff.mpr rfl,set_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def proceed (h : Memory) : Outcome Cell Objects.Value :=
  match h.extra.phase with
  | .suspendedStart | .suspendedYield => enter (set h .executing h.extra.pending)
  | .completed => output h .undef true
  | .executing => (.typeError,h)

def dispatch (xs : List Number) (id : ObjectId) : Calls Cell
  | 3,.object 8,[],h =>
    let (j,t) := generate h xs
    (.normal (.object j),t)
  | 7,.object i,[],h => (.normal (.object i),h)
  | 6,.object i,[],h => if i = id then proceed h else (.typeError,h)
  | _,_,_,h => (.typeError,h)

def hooks (xs : List Number) (id : ObjectId) : Assignment.Closing.Hooks Cell :=
  ⟨dispatch xs id,fun _ fn => decide (fn=2 ∨ fn=3 ∨ fn=6 ∨ fn=7)⟩

def acquired (xs : List Number) (id src : ObjectId) (h t : Memory) :=
  Spread.acquire (operations (hooks xs id) true src 0) h = .ready ⟨id,.object 6⟩ t

theorem direct (xs : List Number) :
    base.node 8 = none ∧ acquired xs 8 8 (generate base xs).2 (generate base xs).2 :=
  ⟨rfl,rfl⟩

theorem custom (xs : List Number) (v : Number) :
    (overridden v).node 9 = none ∧
    acquired xs 9 8 (overridden v) (generate (overridden v) xs).2 :=
  ⟨rfl,rfl⟩

def emptyObject : Memory := (base.allocate {prototype := some 0}).2
def boxedNumber : Memory := (emptyObject.allocate {prototype := some 8}).2

theorem no_method (xs : List Number) :
    Spread.acquire (operations (hooks xs 0) true 8 0) emptyObject =
      .failed .method (some .typeError) emptyObject ∧
    Spread.acquire (operations (hooks xs 0) true 9 0) boxedNumber =
      .failed .method (some .typeError) boxedNumber := ⟨rfl,rfl⟩

end JsProof.Test262.MathSumIterator

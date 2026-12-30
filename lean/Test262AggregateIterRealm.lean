import Test262AggregateIterList

/-!
Ordinary own getters, methods and fresh result objects. Record both externally visible pushes and internal callback events. Allocate a distinct harness error upon a user throw, inheriting the pinned harness constructor. Unsupported dispatch marks the state and cannot satisfy an assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

inductive Failure where
  | methodGetThrows | methodNotCallable
  | methodThrows | methodUndef | methodText (s : Text)
  | nextGetThrows | nextNotCallable
  | nextThrows | nextUndef | nextText (s : Text)
  | doneThrows
  deriving Repr, Lean.ToExpr

structure Actions where
  first : Nat
  second : Nat
  third : Nat
  string : Text
  deriving Repr, Lean.ToExpr

inductive Scenario where
  | failure (f : Failure)
  | counter (limit : Nat)
  | order (labels : Actions)
  deriving Repr, Lean.ToExpr

inductive Op where
  | convert | getter | iterator | nextGetter | next | doneGetter | value
  deriving Repr, DecidableEq

structure Memory where
  count : Nat := 0
  values : List Nat := []
  calls : List Op := []
  iterator : Option ObjectId := none
  current : Option ObjectId := none
  unsupported : Bool := false

abbrev Store := Heap Memory
abbrev End := Outcome Memory V

def plain : Object := {prototype := some 0}
def method (i : ObjectId) := Descriptor.fresh (.object i)
def accessor (i : ObjectId) := Descriptor.accessor (some i) none true true
def symbol := 2
def tag := Key.symbol symbol
def root := 21
def proto := 20
def ctor := 19
def sender := 23
def arrayRoot := 22
def firstId := 30
def constructor : Object := {
  prototype := some 3
  properties := [(varKey "prototype",.data (.object proto) false false false)]}

def Scenario.input : Scenario → Object
  | .failure .methodGetThrows | .failure .methodNotCallable => plain.put tag (accessor 24)
  | _ => plain.put tag (method 25)

def Scenario.stream : Scenario → Object
  | .failure .nextGetThrows | .failure .nextNotCallable => plain.put nextKey (accessor 26)
  | _ => plain.put nextKey (method 27)

def initial (sc : Scenario) : Store :=
  ⟨ErrorAbrupt.initial.nodes ++ [constructor,{prototype := some 4},sc.input,plain,
    plain.put Objects.Conversion.toStringKey (method 29),plain,plain,plain,plain,plain,plain],{}⟩

def mark (h : Store) (op : Op) : Store := {h with extra := {h.extra with calls := h.extra.calls ++ [op]}}
def push (h : Store) (n : Nat) : Store := {h with extra := {h.extra with values := h.extra.values ++ [n]}}
def invalid (h : Store) : End := (.typeError,{h with extra := {h.extra with unsupported := true}})

def fresh (h : Store) (o : Object) : End :=
  let (i,t) := h.allocate o
  (.normal (.object i),t)

def rejectTest (h : Store) : End :=
  let (i,t) := h.allocate (ErrorAbrupt.testError [])
  (.throwValue (.object i),t)

theorem rejected {h : Store} (ok : h.node ErrorAbrupt.testProto = some ErrorAbrupt.testPrototype)
    (call : Calls Memory) :
    let t := (rejectTest h).2
    let i := h.nodes.length
    h.node i = none ∧ (rejectTest h).1 = .throwValue (.object i) ∧
    Get call t i (varKey "constructor") (.object i) 2 (.normal (.object ErrorAbrupt.testCtor),t) ∧
    t.extra = h.extra :=
  ⟨h.allocate_fresh (ErrorAbrupt.testError []),rfl,⟨_,.parent (h.node_allocate (ErrorAbrupt.testError [])) rfl rfl
    (.own (Heap.allocate_preserves ok _) rfl),.data⟩,rfl⟩

def deliver (h : Store) (o : Object) : End :=
  let (i,t) := h.allocate o
  (.normal (.object i),{t with extra := {t.extra with current := some i}})

def makeIterator (sc : Scenario) (h : Store) : End :=
  let (i,t) := h.allocate sc.stream
  (.normal (.object i),{t with extra := {t.extra with iterator := some i}})

def openIterator (sc : Scenario) (h : Store) : End :=
  let t := mark h .iterator
  match sc with
  | .failure .methodThrows => rejectTest t
  | .failure .methodUndef => (.normal .undef,t)
  | .failure (.methodText s) => (.normal (text s),t)
  | .order act => makeIterator sc (push t act.second)
  | _ => makeIterator sc t

def counted (n limit : Nat) :=
  (plain.put doneKey (.fresh (.primitive (.flag (decide (n = limit)))))).put valueKey (accessor 28)

def advance (sc : Scenario) (h : Store) : End :=
  let t := mark h .next
  match sc with
  | .failure .nextThrows => rejectTest t
  | .failure .nextUndef => (.normal .undef,t)
  | .failure (.nextText s) => (.normal (text s),t)
  | .failure .doneThrows => deliver t (plain.put doneKey (accessor 28))
  | .order act => deliver (push t act.third) (plain.put doneKey (.fresh (.primitive (.flag true))))
  | .counter limit =>
    let n := t.extra.count + 1
    deliver {t with extra := {t.extra with count := n}} (counted n limit)
  | _ => invalid t

end JsProof.Test262.AggregateIter

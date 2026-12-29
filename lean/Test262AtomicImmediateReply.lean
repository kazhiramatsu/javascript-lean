import Test262AtomicImmediateTimeout
import ObjectAccess

/-!
DoWait in ECMA-262 (2025), async mode steps 16–21. The comparison precedes
the timeout branch. Publish a fresh ordinary result with two own data properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicImmediate
open Objects.TypedArrays (Element Fixed Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar)

open Objects (Heap Object ObjectId Key Calls get)

inductive Answer where
  | mismatch | timed
  deriving Lean.ToExpr, Repr, DecidableEq

def Answer.name : Answer → String
  | .mismatch => "not-equal"
  | .timed => "timed-out"

def Answer.string (a : Answer) := ascii a.name

/-- Missing output is outside the immediate fragment. -/
def choose (expected observed : Int) (delay : Delay) : Option Answer :=
  if expected ≠ observed then some .mismatch
  else if delay = .zero then some .timed
  else none

inductive Immediate (v w : Int) (d : Delay) : Answer → Prop where
  | mismatch : v ≠ w → Immediate v w d .mismatch
  | timed : v = w → d = .zero → Immediate v w d .timed

theorem choose_iff : choose v w d = some a ↔ Immediate v w d a := by
  constructor
  · intro ok
    rw [choose] at ok
    split at ok
    next different => cases ok; exact .mismatch different
    next same =>
      split at ok
      next zero => cases ok; exact .timed (Decidable.not_not.mp same) zero
      next => cases ok
  · intro ok
    cases ok with
    | mismatch ne => rw [choose,ite_eq_left ne]
    | timed eq zero => rw [choose,ite_eq_right (fun h => h eq),ite_eq_left zero]

theorem outside_iff : choose v w d = none ↔ v = w ∧ d ≠ .zero := by
  by_cases eq : v = w
  · rw [choose,ite_eq_right (fun h => h eq)]
    by_cases zero : d = .zero
    · rw [ite_eq_left zero]
      exact ⟨fun h => (by cases h),fun h => (h.2 zero).elim⟩
    · rw [ite_eq_right zero]
      exact ⟨fun _ => ⟨eq,zero⟩,fun _ => rfl⟩
  · rw [choose,ite_eq_left eq]
    exact ⟨fun h => (by cases h),fun h => (eq h.1).elim⟩

def asyncKey : Key := .string (ascii "async")
def valueKey : Key := .string (ascii "value")
def empty (proto : ObjectId) : Object := {prototype := some proto}
def mark (proto : ObjectId) :=
  (empty proto).put asyncKey (.fresh (.primitive (.flag false)))
def filled (proto : ObjectId) (a : Answer) :=
  (mark proto).put valueKey (.fresh (.primitive (.text a.string)))

theorem descriptors (proto : ObjectId) (a : Answer) :
    (filled proto a).prototype = some proto ∧
    (filled proto a).creationOrder = [asyncKey,valueKey] ∧
    (filled proto a).own asyncKey = some (.data (.primitive (.flag false)) true true true) ∧
    (filled proto a).own valueKey = some (.data (.primitive (.text a.string)) true true true) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The promise capability is fresh but unreachable by user code on each
fast path. Waiters and ready jobs are retained, including unrelated work. -/
structure External (S : Type) where
  state : S
  waiters : List Nat
  jobs : List Nat
  nextCapability : Nat

abbrev World (S : Type) := Heap (External S)

variable {S : Type}

def initial (h : World S) (proto : ObjectId) : ObjectId × World S :=
  let (id,h') := h.allocate (empty proto)
  (id,{h' with extra := {h.extra with nextCapability := h.extra.nextCapability + 1}})

def publish (h : World S) (proto : ObjectId) (a : Answer) : ObjectId × World S :=
  let (id,h') := initial h proto
  let h'' := h'.setNode id (mark proto)
  (id,h''.setNode id (filled proto a))

theorem fresh (h : World S) (proto : ObjectId) (a : Answer) :
    h.node (publish h proto a).1 = none ∧
    (publish h proto a).2.node (publish h proto a).1 = some (filled proto a) := by
  refine ⟨h.allocate_fresh (empty proto),?_⟩
  apply Heap.node_setNode
  apply Heap.node_setNode
  exact h.node_allocate (empty proto)

theorem keeps (h : World S) (proto : ObjectId) (a : Answer) (old : h.node i = some obj) :
    (publish h proto a).2.node i = some obj := by
  have ne : i ≠ h.nodes.length := by
    intro eq
    rw [eq] at old
    have unbound : h.node h.nodes.length = none := h.allocate_fresh (empty proto)
    rw [unbound] at old
    cases old
  change (((initial h proto).2.setNode _ _).setNode _ _).node i = _
  rw [Heap.node_setNode_other _ ne,Heap.node_setNode_other _ ne]
  exact Heap.allocate_preserves old (empty proto)

theorem no_jobs (h : World S) (proto : ObjectId) (a : Answer) :
    (publish h proto a).2.extra =
      {h.extra with nextCapability := h.extra.nextCapability + 1} := rfl

theorem reads (h : World S) (proto : ObjectId) (a : Answer) (call : Calls (External S)) :
    let (id,k) := publish h proto a
    get call k id asyncKey (.object id) 1 = some (.normal (.primitive (.flag false)),k) ∧
    get call k id valueKey (.object id) 1 = some (.normal (.primitive (.text a.string)),k) := by
  have hit := (fresh h proto a).2
  dsimp only
  constructor
  · rw [Objects.get,Objects.search,hit]; rfl
  · rw [Objects.get,Objects.search,hit]; rfl

end JsProof.Test262.AtomicImmediate

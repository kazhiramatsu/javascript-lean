import Test262IteratorProposalOrder
import Test262IteratorProposalArrays

/-! Search on an actual Array.prototype.values iterator, followed
by direct next requests on that same iterator. Missing return leaves
the completion and the heap intact for every kind of completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalRetained
open Objects
open Assignment.Closing (returnKey Hooks Closed close_iff)
open IteratorTrace (Memory data)
open IteratorMapped (advance load openArray)
open IteratorPlan (staticRead)
open IteratorStream (arrayNext)
open IteratorProposalArrays (hooks)
open IteratorProposalDirect (invoke Arguments)
open IteratorProposal (Method)
open IteratorProposalValidation (Argument)
open IteratorProposalSequence (value)
open Keyed.Constructor (nextKey doneKey valueKey)
open GeneratorMeta (key V)

theorem no_effect {S A : Type} {h : Heap S} {i : ObjectId}
    (noneHere : Search h i returnKey h.nodes.length none)
    (ops : Hooks S) (prior : Objects.Completion A) :
    Closed ops h i prior (prior,h) := by
  exact ⟨(.normal .undef,h),⟨none,noneHere,.absent⟩,Assignment.Closing.absent prior h⟩

theorem unchanged {A : Type} {h t : Memory} {i : ObjectId}
    (noneHere : Search h i returnKey h.nodes.length none)
    {ops : Hooks IteratorTrace.Cell} {prior result : Objects.Completion A}
    (closed : Closed ops h i prior (result,t)) :
    prior = result ∧ t = h ∧ load i t = load i h := by
  have same := Option.some.inj ((close_iff.mpr closed).symm.trans
    (close_iff.mpr (no_effect noneHere ops prior)))
  cases same
  exact ⟨rfl,rfl,rfl⟩

structure Expected where
  done : Bool
  expected : Option Nat
  deriving Repr, Lean.ToExpr

def Expected.value (e : Expected) : V := (e.expected.map IteratorProposalSequence.value).getD .undef

structure Program where
  numbers : List Nat
  item : Argument
  result : Bool
  next : List Expected
  deriving Repr, Lean.ToExpr

def Program.args (p : Program) : Arguments := ⟨.includes,p.item,none⟩

def one (i : ObjectId) (h : Memory) (e : Expected) : Option Memory := do
  guard (decide (staticRead h i nextKey = some (.object arrayNext)))
  let (.normal (.object j),t) ← advance i h | none
  guard (decide (staticRead t j doneKey = some (.primitive (.flag e.done)) ∧
    staticRead t j valueKey = some e.value))
  return t

def run (i : ObjectId) (h : Memory) : List Expected → Option Memory
  | [] => some h
  | e::es => (one i h e).bind fun t => run i t es

def execute (p : Program) : Option Memory := do
  let (a,h) ← IteratorMapped.literal IteratorProposal.initial p.numbers
  let (b,t) ← openArray h a none
  let i := b.source
  let .none ← search t i returnKey t.nodes.length | none
  guard (decide (staticRead t i (key "includes") = some (.object Method.includes.id)))
  let (.normal (.primitive (.flag result)),u) ← invoke (hooks i) t (.object i) false p.args | none
  guard (decide ((data u).invalid = false ∧ result = p.result))
  let .none ← search u i returnKey u.nodes.length | none
  run i u p.next

def check (p : Program) := (execute p).isSome

end JsProof.Test262.IteratorProposalRetained

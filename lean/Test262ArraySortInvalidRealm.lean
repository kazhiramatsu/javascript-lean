import Test262ArraySortInvalidRead

/-!
Projection used by the two Script shapes. Only [[Call]] presence and the
default String conversion are observable on specific literal comparators.
There are no writes, identity tests or proxy actions on these literals.
Canonical representatives of each literal kind may therefore be reused.
The poisoned receiver has a real getter. With undefined as comparator it
would run and throw a fresh Test262Error instead of a TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

def getterId := ArrayCopy.numberId
def objectId := ArrayCopy.speciesId
def regexpId := ArrayCopy.userProto
def emptyId := expected
def freshId := repeated
def vectorId := global

def Arg.value : Arg → V
  | .primitive d => .primitive d
  | .symbol => .symbol 13
  | .emptyObject => .object objectId
  | .emptyArray => .object emptyId
  | .regexp => .object regexpId

def Body.method : Body → Method
  | .fixed .. => .sort
  | .each .. => .toSorted

def Body.name : Body → String
  | .fixed .. => "sort"
  | .each .. => "toSorted"

def Body.vector : Body → Object
  | .fixed .. => plain
  | .each xs .. => Arrays.build (some arrayProto) xs.length (xs.map fun x => some x.value)

def poison := plain.put lengthKey (.accessor (some getterId) none true true)

def Program.initial (p : Program) : Memory :=
  let a := IteratorCells.arrayPrototype.put (key p.body.name)
    (.data (.object methodId) true false true)
  let sample := Arrays.build (some arrayProto) 1 [some (num p.sample)]
  let h := ArrayCopy.initial .sorted sample poison p.body.vector
  let h := (h.setNode arrayProto a).setNode objectId plain
  let h := (h.setNode emptyId (literal [])).setNode freshId (literal [])
  h.setNode regexpId plain

def barrier := ArrayCopy.barrier control getterId

def comparison (_ : Memory) : V → Option (Option ArraySort.Keyer)
  | .primitive .undef => some (some ArrayCopy.defaultKey)
  | .primitive _ | .symbol _ => some none
  | .object i => if i = objectId ∨ i = emptyId ∨ i = regexpId then some none else none

def ops : ArraySort.Ops State := ⟨ArrayCopy.range .plain barrier, comparison⟩

theorem classifications (p : Program) :
    p.initial.node objectId = some plain ∧ p.initial.node emptyId = some (literal []) ∧
    p.initial.node regexpId = some plain ∧ p.initial.node getterId = some ArrayAt.fn ∧
    p.initial.node control = some poison := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem getter_throws (p : Program) :
    Get barrier p.initial control lengthKey (.object control) p.initial.nodes.length
      (ArrayCopy.raise ArrayCopy.testProto p.initial) := get_iff.mpr rfl

theorem if_undefined (p : Program) (m : Method) :
    let ex := exception ArrayCopy.testProto p.initial
    ArraySort.prepare ops p.initial ⟨m,.object control,.undef⟩ =
      some (.throwValue ex.1,ex.2) ∧
      Executes ops p.initial ⟨m,.object control,.undef⟩ (.throwValue ex.1,ex.2) 0 ∧
      freshError ex.2 ex.1 ArrayCopy.testProto = true :=
  ⟨rfl,.thrown rfl,(ArrayPrepare.identifies _ _ _).mpr rfl⟩

def Arg.invalid : Arg → Bool
  | .primitive .undef => false
  | _ => true

theorem rejects {a : Arg} (bad : a.invalid = true) (h : Memory) :
    ArraySort.Gate.Rejected ops h a.value := by
  cases a with
  | primitive d =>
    cases d
    all_goals first | cases bad;done | exact ⟨(by intro eq; cases eq),rfl⟩
  | _ => exact ⟨(by intro eq; cases eq),rfl⟩

theorem not_a_function (h : Memory) (m : Method) (v : V) :
    ops.comparison h (.object methodId) = none ∧
    (∀ c : Arg, c.invalid = true →
      Executes ops h ⟨m,v,c.value⟩ (.typeError,h) 0) :=
  ⟨rfl,fun _ bad => (ArraySort.Gate.before_receiver (rejects bad h) m v).2.1⟩
end JsProof.Test262.ArraySortInvalid

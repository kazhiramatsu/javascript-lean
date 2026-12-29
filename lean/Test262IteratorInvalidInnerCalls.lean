import Test262IteratorInvalidInnerRealm

/-! Reject-primitives, missing @@iterator and a method producing a plain
object are three different paths. On the last two the TypeError comes
from IteratorNext, after the undefined next method was captured. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInvalidInner
open Objects Iteration
open GeneratorMeta (V)
open IteratorTrace (Memory Cell Response root allocate stuck)
open IteratorClosure (userReturn)
open IteratorInputs (userNext callback)
open Assignment.Closing (Hooks)
open ArrayCallback (indexValue)
open Keyed.Constructor (nextKey)

structure Job where
  spec : Spec
  outer : ObjectId
  value : V

def invoke (j : Job) : Calls Cell := fun fn self args h =>
  if fn == userReturn then
    if self = .object j.outer ∧ args = [] then IteratorLazy.finish h j.outer j.spec.field else stuck h
  else if fn == userNext then
    if self = .object j.outer ∧ args = [] then IteratorInnerThrow.outerStep h j.spec.initial
    else stuck h
  else if fn == callback then
    if self = .undef ∧ args = [indexValue j.spec.initial,indexValue 0] then (.normal j.value,h)
    else stuck h
  else if fn == methodId then
    match j.value with
    | .object id =>
      if self = .object id ∧ args = [] ∧ IteratorPlan.staticRead h id slot = some (.object methodId)
      then allocate h {prototype := some root} else stuck h
    | _ => stuck h
  else stuck h

def hooks (j : Job) : Hooks Cell :=
  ⟨invoke j,fun _ i => i == userNext || i == userReturn || i == callback || i == methodId⟩

def context (j : Job) := {IteratorInputs.context with hooks := hooks j}

theorem primitive (ops : Hooks Cell) (h : Memory) (x : Values.Datum) :
    flattenable ops h iteratorId (.primitive x) = some (.typeError,h) := rfl

theorem symbol (ops : Hooks Cell) (h : Memory) (x : SymbolId) :
    flattenable ops h iteratorId (.symbol x) = some (.typeError,h) := rfl

def Late (ops : Hooks Cell) (h : Memory) (i j : ObjectId) (t : Memory) :=
  flattenable ops h iteratorId (.object i) = some (.normal ⟨j,.undef⟩,t) ∧
  Iteration.step ops true ⟨j,.undef⟩ t = some (.failed .advance .typeError,t)

theorem plain {ops : Hooks Cell} {h : Memory} {i}
    (absent : Get ops.call h i slot (.object i) h.nodes.length (.normal .undef,h))
    (missing : Get ops.call h i nextKey (.object i) h.nodes.length (.normal .undef,h)) :
    Late ops h i i h := by
  refine ⟨?_,rfl⟩
  rw [plain_fallback absent]
  exact direct_iff.mpr ⟨_,missing,rfl⟩

theorem supplied {ops : Hooks Cell} {h t : Memory} {i j fn}
    (found : Get ops.call h i slot (.object i) h.nodes.length (.normal (.object fn),h))
    (callable : ops.callable h fn = true)
    (called : ops.call fn (.object i) [] h = (.normal (.object j),t))
    (missing : Get ops.call t j nextKey (.object j) t.nodes.length (.normal .undef,t)) :
    Late ops h i j t := by
  refine ⟨?_,rfl⟩
  rw [iterable_supplied found callable called]
  exact direct_iff.mpr ⟨_,missing,rfl⟩

theorem returned (j : Job) (h : Memory) :
    (hooks j).call userReturn (.object j.outer) [] h = IteratorLazy.finish h j.outer j.spec.field := by
  change (if Objects.Value.object j.outer = .object j.outer ∧ ([] : List V) = [] then _ else _) = _
  rw [ite_eq_left ⟨rfl,rfl⟩]

end JsProof.Test262.IteratorInvalidInner

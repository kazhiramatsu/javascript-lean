import Test262HTMLDDAIterator
import Test262AsyncPromise

/-! The asynchronous hook is an object even though it emulates
undefined in selected Annex B operations. The sync fallback would
throw a distinct harness error, but its getter never runs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAAsync
open Objects
open HTMLDDAGetMethod
open HTMLDDAIterator
open GeneratorMeta (V key)

structure Program where
  typeError : Bool
  width : Nat
  deriving Repr, Lean.ToExpr

def iter : ObjectId := 3
def src : Object := {prototype := some root, properties := [
  (asyncKey,.data tag true true true),
  (iteratorKey,.accessor (some getterId) none true true)]}

def poison : Object := {prototype := some root}
def input := ((initial.allocate src).2.allocate poison).2

def handler : Calls Trace := fun i self args h =>
  if i = getterId then
    let (exception,t) := (logEvent h (.getter self)).allocate {}
    (.throwValue (.object exception),t)
  else call i self args h

theorem fallback : Get handler input iter iteratorKey (.object iter) input.nodes.length
    (.throwValue (.object 5),((logEvent input (.getter (.object iter))).allocate {}).2) :=
  get_iff.mpr rfl

theorem direct (fn : Calls Trace) :
    Get fn input iter asyncKey (.object iter) input.nodes.length (.normal tag,input) :=
  get_iff.mpr rfl

def received := after input iter
def start : Option (Outcome Trace ObjectId) := do
  let t ← method input iter asyncKey
  return Iteration.requireObject (Keyed.Constructor.call ops t iter [] tag)

def Acquisition : Prop :=
  Get getter initial hostId (key "IsHTMLDDA") (.object hostId) 1 (.normal tag,initial) ∧
  (∀ fn, Get fn input iter asyncKey (.object iter) input.nodes.length (.normal tag,input)) ∧
  Method input iter asyncKey input ∧ Rejected input iter received ∧
  start = some (.typeError,received) ∧ received.extra = [.call (.object iter) []]

theorem acquire_failed : Acquisition :=
  ⟨published,direct,method_ok rfl,rejected _ _,rfl,rfl⟩

inductive Reaction where
  | report | done
  deriving Repr

abbrev Jobs := Async.State Reaction
def errorId : ObjectId := 9
def errorResult : Async.Outcome := .rejected (.object errorId)
def undefined : Async.Outcome := .fulfilled (.scalar .undef)
def idle : Jobs := {}
def failure := idle.alloc.notify 0 [] errorResult

-- AsyncFunctionStart catches the abrupt completion before the
-- function returns. No Await reaction has yet been installed.
theorem rejected_early :
    Acquisition ∧ idle.alloc.settle 0 errorResult = some failure ∧
    failure.lookup 0 = some (.settled errorResult) ∧
    failure.unhandled = [0] ∧ failure.queue = [] :=
  ⟨acquire_failed,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.HTMLDDAAsync

import Test262IteratorLazyClass

/-! Early abrupt completions. Calling next can throw directly or it
can create an ordinary object whose done or value getter throws.
Getter calls require that exact result object as their receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLazy
open Objects
open IteratorTrace (Memory Cell Response root allocate stuck)
open IteratorInputs (callback userNext)
open IteratorClosure (Field on userReturn)
open IteratorProxyValue (raise)
open GeneratorMeta (V)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (Hooks)
open Iteration.Guard (Context)
open Iteration.Helper (Point Closure action failure Reaches)

inductive Failure where
  | call | done | value | echo
  deriving Repr, Lean.ToExpr

def getter (fn : ObjectId) : Descriptor := .accessor (some fn) none true true

def abrupt (h : Memory) (key : Key) : Response :=
  let (fn,t) := h.allocate IteratorShape.ordinaryFunction
  allocate t {prototype := some root, properties := [(key,getter fn)]}

def advance (h : Memory) (args : List V) : Failure → Response
  | .call => raise h
  | .done => abrupt h doneKey
  | .value => abrupt h valueKey
  | .echo => (.normal (args.headD .undef),h)

def isGetter (h : Memory) (j fn : ObjectId) (body : Failure) : Bool :=
  match body with
  | .done => (h.node j).any fun o => decide (o.own doneKey = some (getter fn))
  | .value => (h.node j).any fun o => decide (o.own valueKey = some (getter fn))
  | _ => false

def finish (h : Memory) (i : ObjectId) (f : Field) : Response :=
  match IteratorClosure.finish h i (some f) with
  | (.normal (.primitive .undef),t) => allocate t {prototype := some root, properties := [(doneKey,.fresh (on true))]}
  | _ => stuck h

theorem finish_written {h i f j u} (ok : finish h i f = (.normal (.object j),u)) :
    ∃ t, Objects.Set IteratorTrace.call h i IteratorClosure.closedKey (on f.write)
      (.object i) h.nodes.length (.normal true,t) ∧
      allocate t {prototype := some root,properties := [(doneKey,.fresh (on true))]} =
        (.normal (.object j),u) := by
  unfold finish at ok
  split at ok
  next put => exact ⟨_,IteratorClosure.closed put,ok⟩
  · cases ok

def invoke (i : ObjectId) (body : Failure) (f : Field) : Calls Cell :=
  fun fn self args h =>
    match self with
    | .object id =>
      if id == i && fn == userNext then advance h args body
      else if !args.isEmpty then stuck h
      else if id == i && fn == userReturn then finish h i f
      else if isGetter h id fn body then raise h
      else stuck h
    | _ => stuck h

def hooks (i : ObjectId) (body : Failure) (f : Field) : Hooks Cell :=
  ⟨invoke i body f,fun _ fn => fn == userNext || fn == userReturn || fn == callback⟩

def context (i : ObjectId) (body : Failure) (f : Field) : Context Cell :=
  {IteratorInputs.context with hooks := hooks i body f}

theorem no_forward (i : ObjectId) (h : Memory) (f : Field) :
    (hooks i .echo f).call userNext (.object i) [] h = (.normal .undef,h) := by
  dsimp only [hooks,invoke]
  rw [show (i == i) = true from Nat.beq_refl _]
  rfl

/-- A failing outer step ends the segment immediately with the heap
of that step, irrespective of whether the value was requested. -/
theorem preserves {S : Type} {ops : Closure S} {p : Point} {h t : Heap S} {read stage why}
    (rule : action p = .stepOuter read)
    (got : Iteration.Moved ops.hooks read ops.outer h (.failed stage why,t)) :
    Reaches ops h p 1 (p.cursor,failure why,t) :=
  .done (.outer rule got rfl)

def argument : IteratorPlan.Argument → Option V
  | .limit n => some (ArrayCallback.indexValue n)
  | .callable _ none => some (.object callback)
  | _ => none

end JsProof.Test262.IteratorLazy

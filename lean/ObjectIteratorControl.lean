import ObjectIteratorFlattenable
import ObjectIteratorResult

/-!
Generator state of a branded iterator helper, with a suspended
flatMap inner record when needed. Every callback receives the heap at
the precise invocation point. Re-entry sees the exposed phase without
recursively evaluating a blocked continuation. ECMA-262 (2025)
§§27.1.2.1.1–2, 27.1.4.6, 27.5.3.2–4.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Helper
open Assignment.Closing (Hooks Closed close close_iff)

variable {S : Type}

inductive Phase where
  | suspendedStart
  | executing
  | suspendedYield (inner : Option Record)
  | completed

inductive Request where
  | next
  | leave
  deriving Repr, Lean.ToExpr, DecidableEq

structure Cell (S : Type) where
  phase : Phase
  data : S

abbrev Memory (S : Type) := Heap (Cell S)
abbrev Answer (S : Type) := Outcome (Cell S) Value
abbrev Closing (S : Type) := Outcome (Cell S) Unit

structure Yielded where
  value : Value
  inner : Option Record := none

abbrev Segment (S : Type) := Outcome (Cell S) (Option Yielded)

structure Machine (S : Type) where
  hooks : Hooks (Cell S)
  prototype : ObjectId
  outer : Record
  work : Option Record → Memory S → Option (Segment S)

def phase (h : Memory S) (q : Phase) : Memory S :=
  {h with extra := {h.extra with phase := q}}

def output (proto : ObjectId) (v : Value) (done : Bool) (h : Memory S) : Answer S :=
  let (i,t) := IteratorResult.create h proto v done
  (.normal (.object i),t)

def completed (proto : ObjectId) (h : Memory S) : Answer S :=
  output proto .undef true h

def finish (proto : ObjectId) : Segment S → Answer S
  | (.normal (some item),h) =>
    output proto item.value false (phase h (.suspendedYield item.inner))
  | (.normal none,h) => completed proto (phase h .completed)
  | (.throwValue e,h) => (.throwValue e,phase h .completed)
  | (.typeError,h) => (.typeError,phase h .completed)

def finishClose (proto : ObjectId) (out : Closing S) : Answer S :=
  finish proto (out.map (fun _ => none))

/-- A re-entrant request never evaluates work on a running or completed
helper. Completed next and return both allocate fresh done results. -/
def immediate (proto : ObjectId) (h : Memory S) (_q : Request) : Option (Answer S) :=
  match h.extra.phase with
  | .executing => some (.typeError,h)
  | .completed => some (completed proto h)
  | _ => none

def closePair (ops : Hooks (Cell S)) (h : Memory S) (outer : ObjectId) :
    Option Record → Option (Closing S)
  | none => close ops h outer (.normal ())
  | some r => do
    let (pending,t) ← close ops h r.iterator (.normal ())
    close ops t outer pending

inductive PairClosed (ops : Hooks (Cell S)) (h : Memory S) (outer : ObjectId) :
    Option Record → Closing S → Prop where
  | direct (outerClosed : Closed ops h outer (.normal ()) out) :
      PairClosed ops h outer none out
  | nested {inner : Record}
      (innerClosed : Closed ops h inner.iterator (.normal ()) (pending,t))
      (outerClosed : Closed ops t outer pending out) : PairClosed ops h outer (some inner) out

def resume (machine : Machine S) (h : Memory S) (q : Request) : Option (Answer S) :=
  match h.extra.phase,q with
  | .executing,_ => some (.typeError,h)
  | .completed,_ => some (completed machine.prototype h)
  | .suspendedStart,.leave =>
    (close machine.hooks (phase h .completed) machine.outer.iterator (.normal ())).map
      (finishClose machine.prototype)
  | .suspendedYield inner,.leave =>
    (closePair machine.hooks (phase h .executing) machine.outer.iterator inner).map
      (finishClose machine.prototype)
  | .suspendedStart,.next =>
    (machine.work none (phase h .executing)).map (finish machine.prototype)
  | .suspendedYield inner,.next =>
    (machine.work inner (phase h .executing)).map (finish machine.prototype)

inductive Resumed (m : Machine S) (h : Memory S) : Request → Answer S → Prop where
  | busy (active : h.extra.phase = .executing) :
      Resumed m h q (.typeError,h)
  | stopped (ended : h.extra.phase = .completed) :
      Resumed m h q (completed m.prototype h)
  | before (start : h.extra.phase = .suspendedStart)
      (closed : Closed m.hooks (phase h .completed) m.outer.iterator (.normal ()) out) :
      Resumed m h .leave (finishClose m.prototype out)
  | after (saved : h.extra.phase = .suspendedYield inner)
      (closed : PairClosed m.hooks (phase h .executing) m.outer.iterator inner out) :
      Resumed m h .leave (finishClose m.prototype out)
  | begin (start : h.extra.phase = .suspendedStart)
      (ran : m.work none (phase h .executing) = some segment) :
      Resumed m h .next (finish m.prototype segment)
  | again (saved : h.extra.phase = .suspendedYield inner)
      (ran : m.work inner (phase h .executing) = some segment) :
      Resumed m h .next (finish m.prototype segment)

end Helper

end JsProof.Objects.Iteration

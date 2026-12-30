import Test262TemporalRoundUnits
import ObjectDelete
import ObjectDefineOwn
import ObjectTemporalRenderDuration
import Test262Decimal

/-!
Lifting the getter installation loop to the heap. The projection
reserves node 1 for Object.prototype. The other intrinsic properties
are outside the set of keys that this Script can inspect or modify.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShorthand
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)
open TemporalInvalid (Op)
open TemporalRoundUnits (Added)

inductive Shape where
  | point | duration | total
  deriving Repr, DecidableEq, Lean.ToExpr

def Shape.props : Shape → List Field
  | .point => [.roundingIncrement,.roundingMode]
  | .duration => [.relativeTo,.roundingMode,.roundingIncrement,.largestUnit]
  | .total => [.relativeTo]

def Shape.op : Shape → TemporalInvalid.Op
  | .total => .total
  | _ => .round

def Shape.site (q : Shape) (f : Family) : Site := ⟨f,q.op⟩

def trap (g : ObjectId) := Descriptor.accessor (some g) none false true

def state (w : World S) (o : Object) : World S :=
  {w with heap := w.heap.setNode 1 o}

def extend (w : World S) (o : Object) (f : Field) : World S :=
  state (w.push {} none) (o.put (fieldKey f) (trap w.heap.nodes.length))

/-- Each getter closes over the current iteration's field. The projected
function object has an independent identity and no Temporal slots. -/
inductive Installs : World S → List Field → World S → Prop where
  | done : Installs w [] w
  | step {w t : World S} {o : Object} {f : Field} {fs : List Field} :
      w.heap.node 1 = some o →
      w.heap.node w.heap.nodes.length = none →
      o.own (fieldKey f) = none →
      Properties.Applied o (fieldKey f)
        {getter := some (some w.heap.nodes.length), configurable := some true}
        (o.put (fieldKey f) (trap w.heap.nodes.length)) →
      Installs (extend w o f) fs t → Installs w (f :: fs) t

def addAll : List Field → ObjectId → Object → Object
  | [],_,o => o
  | f::fs,g,o => addAll fs (g+1) (o.put (fieldKey f) (trap g))

def Shape.poison (q : Shape) := addAll q.props 9 {}

def value (f : Field) : V := .primitive (.text (ascii f.name))

def Shape.items (q : Shape) := q.props.map value

def Shape.table (q : Shape) :=
  Arrays.build (some TemporalInvalid.Example.realm.arrayProto) q.items.length (q.items.map some)

def Shape.origin (q : Shape) (f : Family) := TemporalInvalid.Example.world (q.site f)

def Shape.start (q : Shape) (f : Family) := (q.origin f).push q.table none

theorem literal (q : Shape) (f : Family) :
    TemporalTypes.Literal TemporalInvalid.Example.realm (q.origin f) q.items 8 (q.start f) := by
  cases q <;> exact ⟨_,rfl,rfl,rfl⟩

def addGetters : List Field → World S → World S
  | [],w => w
  | _::fs,w => addGetters fs (w.push {} none)

def Shape.active (q : Shape) (f : Family) :=
  state (addGetters q.props (q.start f)) q.poison

theorem installed (q : Shape) (f : Family) :
    Installs (q.start f) q.props (q.active f) := by
  cases q <;> repeat' first
    | exact .done
    | refine .step rfl rfl rfl (Properties.define_iff.mp rfl) ?_

theorem poisoned (q : Shape) (f : Family) :
    (q.active f).heap.node 1 = some q.poison := by
  cases q <;> rfl

abbrev realm := TemporalInvalid.Example.realm

theorem available (q : Shape) (f : Family) :
    Live realm (q.site f) (q.active f) := by
  have h := TemporalInvalid.Example.live (q.site f)
  cases q <;> exact ⟨h.first,h.second,h.method,h.callable,h.error⟩

end JsProof.Test262.TemporalShorthand

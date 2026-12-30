import Test262TemporalShiftErrorCheck
import Test262TemporalInvalidInvoke
import Test262TemporalStringPrecisionCall

/-!
Keep both methods on one prototype with distinct identities, plus the Duration constructor and the nonwritable Number constant. All paths survive allocations in the same realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}

structure Env where
  base : Realm
  subtract : ObjectId
  duration : ObjectId
  number : ObjectId

def Env.here (e : Env) (sub : Bool) : Realm :=
  {e.base with fn := if sub then e.subtract else e.base.fn}

def safeValue := Scalar.safe.literal.value
def safeKey := key "MAX_SAFE_INTEGER"

structure Context (e : Env) (f : Family) (w : World S) : Prop where
  lookup : ∀ sub, Live (e.here sub) (site f sub) w
  different : e.base.fn ≠ e.subtract
  ctor : TemporalBuiltin.ValueSlot w.heap e.base.root "Duration" e.duration
  prototype : TemporalBuiltin.PrototypeSlot w.heap e.duration (e.base.prototype .duration)
  callable : e.base.calls e.base.ctor = true ∧ e.base.calls e.duration = true
  constant : IntrinsicOwn.HasSlot w.heap e.number safeKey (.data safeValue false false false)

variable {e : Env}

theorem Context.keep (c : Context e f w) (ext : w.extendsHeap t) : Context e f t :=
  ⟨fun sub => (c.lookup sub).preserved ext,c.different,TemporalBrand.keeps ext c.ctor,
    TemporalBrand.keeps ext c.prototype,c.callable,TemporalBrand.keeps ext c.constant⟩

theorem Context.receiver (c : Context e f w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap e.base.root e.base.ctor (.ctor f.name) :=
  TemporalBuiltin.resolved strict (.ctor (c.lookup false).first)

theorem Context.operand (c : Context e f w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap e.base.root e.duration (.ctor "Duration") :=
  TemporalBuiltin.resolved strict (.ctor c.ctor)

theorem Context.values (c : Context e f w) (args : List Scalar) :
    ∀ x, x ∈ args → x = Scalar.safe → IntrinsicOwn.Reads w.heap e.number safeKey x.literal.value := by
  intro x _ eq
  subst x
  exact IntrinsicOwn.HasSlot.read c.constant

end JsProof.Test262.TemporalShiftError

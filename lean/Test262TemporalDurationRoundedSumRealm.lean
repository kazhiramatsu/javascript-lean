import ObjectTemporalDurationRoundedSumStep
import Test262TemporalDurationExactSumAdd
import Test262TemporalAccessorGet

/-!
A single realm supplies both Number constants, the inherited getter, formatting method, static comparison and selected arithmetic entry point.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRoundedSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DurationRoundedSum
open Objects.Temporal.SubsecondShift (maximum)
open Rounding (orient)
open Resolution (field Captured save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
open TemporalRound (Held)
open TemporalRelativeType (point)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration}

structure Env where
  slots : TemporalDurationExcess.Env
  compare : ObjectId
  getter : ObjectId

abbrev Env.r (e : Env) := e.slots.base
def Env.access (e : Env) : TemporalAccessor.Realm :=
  ⟨e.r.root,e.r.ctor,e.r.prototype,e.slots.fromFn,e.getter,e.r.calls⟩

def site : TemporalAccessor.Site := ⟨.duration,"microseconds"⟩

structure Context (e : Env) (sub : Bool) (w : World S) : Prop where
  heap : TemporalDurationExcess.Context e.slots sub w
  min : HasSlot w.heap e.slots.number (key "MIN_SAFE_INTEGER")
    (.data (TemporalSubsecondShift.safeValue true) false false false)
  access : TemporalAccessor.Live e.access site w
  order : ValueSlot w.heap e.r.ctor "compare" e.compare
  calls : e.r.calls e.compare = true
  different : e.slots.printFn ≠ e.r.fn

variable {e : Env}

theorem Context.keep (h : Context e sub w) (ext : w.extendsHeap t) : Context e sub t :=
  ⟨h.heap.keep ext,TemporalBrand.keeps ext h.min,h.access.later ext,
    TemporalBrand.keeps ext h.order,h.calls,h.different⟩

theorem Context.printer (h : Context e sub w) : TemporalBinaryDuration.Formatter e.r w :=
  ⟨_,h.different,h.heap.main.first,h.heap.main.second,h.heap.printer,h.heap.calls.2.2,
    h.heap.main.error⟩

namespace Example
open TemporalInvalid.Example (box)
open TemporalSubsecondShift.Example (numeric)

def env : Env :=
  ⟨{TemporalDurationExcess.Example.env with base :=
    {TemporalInvalid.Example.realm with calls := fun i => [3,5,7,8,9,10,12,13].contains i}},12,13⟩

def ctor := TemporalDurationExcess.Example.ctor.put (key "compare") (.data (.object 12) true false true)
def proto (sub : Bool) :=
  (TemporalDurationExcess.Example.proto sub).put (key "microseconds") (TemporalGetter.field 13)

def world (sub : Bool) : World Unit :=
  ⟨⟨[box "Duration" 3,{},{},ctor,proto sub,{},box "constructor" 7,{},{},{},{},numeric,{},{}],()⟩,
    fun _ => none,0⟩

theorem context (sub : Bool) : Context env sub (world sub) := by
  refine ⟨⟨⟨⟨box "Duration" 3,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,⟨proto sub,?_,?_⟩,rfl,⟨box "constructor" 7,rfl,rfl⟩⟩,
    ⟨ctor,rfl,rfl⟩,⟨proto sub,rfl,?_⟩,⟨proto sub,rfl,?_⟩,⟨rfl,rfl,rfl⟩,
    ⟨{},rfl,rfl,fun _ => rfl⟩,⟨numeric,rfl,rfl⟩⟩,⟨numeric,rfl,rfl⟩,
    ⟨⟨box "Duration" 3,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,⟨proto sub,rfl,?_⟩,rfl,rfl,rfl⟩,
    ⟨ctor,rfl,rfl⟩,rfl,by decide⟩
  all_goals cases sub <;> rfl

end Example

end JsProof.Test262.TemporalDurationRoundedSum

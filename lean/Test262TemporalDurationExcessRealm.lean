import ObjectTemporalDurationExcessInput
import Test262TemporalSubsecondShiftArgument
import Test262TemporalBinaryDurationInvoke

/-!
Connect the static factory, negation, arithmetic and implicit template conversion to a common Duration prototype and range-error realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm}

def action (sub : Bool) := site .duration sub

structure Env where
  base : Realm
  fromFn : ObjectId
  negateFn : ObjectId
  printFn : ObjectId
  number : ObjectId

structure Context (e : Env) (sub : Bool) (w : World S) : Prop where
  main : Live e.base (action sub) w
  factory : ValueSlot w.heap e.base.ctor "from" e.fromFn
  negated : ValueSlot w.heap (e.base.prototype .duration) "negated" e.negateFn
  printer : ValueSlot w.heap (e.base.prototype .duration) "toString" e.printFn
  calls : e.base.calls e.fromFn = true ∧ e.base.calls e.negateFn = true ∧ e.base.calls e.printFn = true
  clean : Clean e.base w
  max : HasSlot w.heap e.number (key "MAX_SAFE_INTEGER")
    (.data (TemporalSubsecondShift.safeValue false) false false false)

variable {e : Env}

theorem Context.keep (h : Context e sub w) (ext : w.extendsHeap t) : Context e sub t :=
  ⟨h.main.preserved ext,TemporalBrand.keeps ext h.factory,TemporalBrand.keeps ext h.negated,
    TemporalBrand.keeps ext h.printer,h.calls,h.clean.preserved ext,TemporalBrand.keeps ext h.max⟩

namespace Example
open TemporalInvalid.Example (box)

def env : Env :=
  ⟨{TemporalInvalid.Example.realm with calls := fun i => [3,5,7,8,9,10].contains i},8,9,10,11⟩

def ctor :=
  (TemporalBuiltin.Example.owner 4).put (key "from") (.data (.object 8) true false true)

def proto (sub : Bool) :=
  ((box (action sub).op.name 5).put (key "negated") (.data (.object 9) true false true)).put
    (key "toString") (.data (.object 10) true false true)

def world (sub : Bool) : World Unit :=
  ⟨⟨[box "Duration" 3,{},{},ctor,proto sub,{},box "constructor" 7,{},{},{},{},
      TemporalSubsecondShift.Example.numeric],()⟩,fun _ => none,0⟩

theorem context (sub : Bool) : Context env sub (world sub) := by
  refine ⟨⟨⟨box "Duration" 3,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,⟨proto sub,?_,?_⟩,rfl,⟨box "constructor" 7,rfl,rfl⟩⟩,
    ⟨ctor,rfl,rfl⟩,⟨proto sub,rfl,?_⟩,⟨proto sub,rfl,?_⟩,⟨rfl,rfl,rfl⟩,
    ⟨{},rfl,rfl,fun _ => rfl⟩,⟨TemporalSubsecondShift.Example.numeric,rfl,rfl⟩⟩
  all_goals cases sub <;> rfl

end Example

end JsProof.Test262.TemporalDurationExcess

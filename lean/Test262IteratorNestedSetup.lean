import Test262IteratorNestedGetters

/-!
The mapper can supply the same closed generator on multiple
visits, throw on inner next, return a primitive or create a new
iterator with its own observable return. Classification of an
error is performed only after the helper stack has unwound.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorNested
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorFrom (ObjectResult)
open IteratorInner (Mapper extend methodEffects)
open IteratorTrace (Action Member insert bump action)

def step (o : ObjectResult) : Action := ⟨none,.step o.done o.value⟩

def closing (name : String) : Action := ⟨some name,.empty⟩

def inner (h : Memory) (next : Action) (name : String) (self : Bool) : ObjectId × Memory :=
  let (slot,h) := if self then
    let (id,t) := h.allocate func
    ([(iteratorKey,Descriptor.fresh (.object id))],t)
    else ([],h)
  let (fn,h) := IteratorTrace.insert h (.action next)
  let (close,h) := IteratorTrace.insert h (.action (closing name))
  h.allocate {prototype := some root,properties := slot ++
    [(nextKey,.fresh (.object fn)),(returnKey,.fresh (.object close))]}

def receiver (id owner : ObjectId) : Actions :=
  ⟨fun _ fn => id == fn,fun _ self args h => do
    guard (decide (self = .object owner) && args.isEmpty)
    return (.normal self,h)⟩

theorem receiver_kept {id owner fn self args h out}
    (ok : (receiver id owner).run fn self args h = some out) :
    self = .object owner ∧ args = [] ∧ out = (.normal self,h) := by
  obtain ⟨_,yes,eq⟩ := unpack ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (guarded yes)
  exact ⟨of_decide_eq_true a,List.isEmpty_iff.mp b,(Option.some.inj eq).symm⟩

def abrupt (outside inside : Number) (next : ObjectResult) : Option Ready := do
  let h := counter (counter initial "outerReturnCalls" outside) "innerReturnCalls" inside
  let t ← IteratorTrace.define h ⟨"TestIterator",.method (step next),
    some (.method (closing "outerReturnCalls"))⟩
  let (i,t) := inner t ⟨none,.raise "Test262Error"⟩ "innerReturnCalls" true
  let .object fn ← staticRead t i iteratorKey | none
  let (base,u) ← IteratorTrace.fresh t "TestIterator" false
  IteratorInner.start (extend (receiver fn i) methodEffects) (constant i) u base

def closedInner (g : Source) : Option (ObjectId × Memory) := do
  let (.object i,t) ← IteratorStream.instantiate initial g | none
  let (.normal _,u) ← IteratorStream.access IteratorShape.ordinary t i returnKey | none
  guard (!(data u).invalid)
  let (fn,h) := IteratorTrace.insert u (.action ⟨none,.raise "Test262Error"⟩)
  let (.normal .true,z) ← Objects.set IteratorTrace.call h i returnKey (.object fn) (.object i)
    h.nodes.length | none
  return (i,z)

theorem before_replace {g i z} (ok : closedInner g = some (i,z)) :
    ∃ t v u fn h, IteratorStream.instantiate initial g = some (.object i,t) ∧
      IteratorStream.access IteratorShape.ordinary t i returnKey = some (.normal v,u) ∧
      IteratorTrace.insert u (.action ⟨none,.raise "Test262Error"⟩) = (fn,h) ∧
      Objects.Set IteratorTrace.call h i returnKey (.object fn) (.object i)
        h.nodes.length (.normal true,z) := by
  obtain ⟨⟨obj,t⟩,made,rest⟩ := unpack ok
  cases obj with
  | object j =>
    obtain ⟨⟨status,u⟩,asked,rest⟩ := unpack rest
    cases status with
    | normal v =>
      obtain ⟨_,_,rest⟩ := unpack rest
      obtain ⟨⟨exit,k⟩,updated,rest⟩ := unpack rest
      cases exit with
      | normal b =>
        cases b with
        | true =>
          cases rest
          exact ⟨t,v,u,_,_,made,asked,rfl,Objects.set_iff.mpr updated⟩
        | false => cases rest
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def invalid (input : Datum) : Mapper := fun h _ _ => do
  let t ← bump h (some "mapperCalls")
  return (.normal (.primitive input),t)

theorem before_rejection {input h v n out} (ok : invalid input h v n = some out)
    (ops : Hooks Cell) :
    bump h (some "mapperCalls") = some out.2 ∧ out.1 = .normal (.primitive input) ∧
    Iteration.flattenable ops out.2 cfg.symbol (.primitive input) = some (.typeError,out.2) := by
  obtain ⟨_,inc,eq⟩ := unpack ok
  cases eq
  exact ⟨inc,rfl,rfl⟩

def freshInner (o : ObjectResult) : Mapper := fun h _ _ =>
  let (i,t) := inner h (step o) "returnCount" false
  some (.normal (.object i),t)

def setup : Setup → Option Ready
  | .finite v reads start limit stop more => finite v reads start limit stop more
  | .getter v reads start done => getter v reads start done
  | .raises outside inside o => abrupt outside inside o
  | .closed g => do
    let (i,t) ← closedInner g
    IteratorInner.generated methodEffects (constant i) t g
  | .nonObject g n input => do
    let (.object i,t) ← IteratorStream.instantiate initial g | none
    IteratorInner.start methodEffects (invalid input) (counter t "mapperCalls" n) i
  | .forwarded g n o =>
    IteratorInner.generated methodEffects (freshInner o) (counter initial "returnCount" n) g
end JsProof.Test262.IteratorNested

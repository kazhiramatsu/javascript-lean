import Test262PromiseDictionaryGateRead
import Test262PromiseCallableCapture
import Test262PromiseSurfaceAccess
import ObjectKeys

/-!
The user-provided resolve returns the number unchanged. Invoke on that number fails because the projected Number.prototype chain supplies no then method. IfAbruptRejectPromise calls the constructor's empty reject function and returns its ordinary receiver synchronously. No fake native promise is allocated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open GeneratorMeta (World fn functionProto link)
open PromiseSurface (access)
open PromiseCallable (create subscribe)
abbrev WorldState := GeneratorMeta.World

def plain : Object := {prototype:=some 0}
def constructor := fn functionProto "Constructor" 1 [link 20 true,
  (key "resolve",.fresh (.object 22))]
def input := plain.put (key "a") (.fresh (num 1))

def before : WorldState :=
  let w := PromiseSurface.initial .plain
  let (_,w) := w.fresh .plain plain
  let (_,w) := w.fresh .plain plain
  let (_,w) := w.fresh .ordinary constructor
  let (_,w) := w.fresh .ordinary (fn functionProto "" 1)
  (w.fresh .plain input).2

def during := (create before .executor).2
def received := (during.fresh .plain {prototype:=some 20}).2

def supplied : WorldState :=
  let (_,w) := received.fresh .ordinary (fn functionProto "" 0)
  let (_,w) := w.fresh .ordinary (fn functionProto "" 0)
  -- The catch callbacks never inspect the error. Reserve the identity
  -- of %TypeError.prototype% without exposing the rest of its chain.
  (w.fresh .partialObject {}).2

-- The two draft functions use the same element shape as their array
-- counterparts. Only the settled variant creates a second closure.
def handlers (v : Variant) := subscribe supplied 0
  (match v with | .all => .all | .settled => .settled false)

structure Frame where
  target : ObjectId
  newTarget : ObjectId
  receiver : ObjectId
  args : List V

def frame : Frame := ⟨21,21,25,[.object 24]⟩

def Shape.matches (c : Shape) : Bool :=
  decide (frame.target = frame.newTarget) &&
  Properties.same (num frame.args.length) (num c.params) &&
  decide (c.kind = GeneratorMeta.ascii (if (received.role 24).callable then "function" else "object")) &&
  decide (received.data 24 (key "length") = some (num c.length))

structure Constructed (c : Shape) : Prop where
  constructor : (before.role frame.target).constructible = true
  newTarget : frame.target = frame.newTarget
  args : frame.args = [.object 24]
  allocated : PromiseCallable.Resident during 24 .executor
  thisFresh : during.heap.node frame.receiver = none
  parent : before.data frame.newTarget (key "prototype") = some (.object 20)
  this : received.heap.node frame.receiver = some {prototype:=some 20}
  count : num frame.args.length = num c.params
  kind : c.kind = GeneratorMeta.ascii "function"
  size : received.data 24 (key "length") = some (num c.length)
  ran : PromiseExecutor.Evaluate {} PromiseCallable.provide PromiseCallable.executeConstructor
  cells : PromiseCallable.executeConstructor.state.cells = ⟨.callback,.callback⟩
  calls : PromiseCallable.executeConstructor.state.invoked = [.both .callback .callback]

theorem constructed {c : Shape} (ok : c.matches = true) : Constructed c := by
  rw [Shape.matches,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨run,_,pair,once⟩ := PromiseCallable.capability_valid
  exact ⟨rfl,rfl,rfl,PromiseCallable.created before .executor,rfl,rfl,rfl,
    (Properties.same_iff _ _).mp ok.1.1.2,of_decide_eq_true ok.1.2,
    of_decide_eq_true ok.2,run,pair,once⟩

def identityResolve : ObjectId → V → List V → Option V
  | 22,.object 21,[v] => some v
  | _,_,_ => none

def emptyReject : ObjectId → V → List V → Option V
  | 27,.undef,[_] => some .undef
  | _,_,_ => none

def deliver (v : Variant) : Option V := do
  let .object id ← PromiseSurface.get supplied frame.target (key "resolve") | none
  let obj ← supplied.heap.node 23
  let [k] := obj.ownKeys | none
  let some d := obj.own k | none
  guard d.enumerable
  let x ← PromiseSurface.get supplied 23 k
  let next ← identityResolve id (.object frame.target) [x]
  let w := (handlers v).world
  guard (next = num 1)
  let (.normal .undef,h) ← get access w.heap 19 (key "then") next 2 | none
  -- Allocate the TypeError of Invoke, then call the supplied reject.
  let (error,_) := h.allocate {prototype:=some 28}
  let .undef ← emptyReject 27 .undef [.object error] | none
  return .object frame.receiver

structure Consumed (v : Variant) : Prop where
  readResolve : Get access supplied.heap frame.target (key "resolve") (.object frame.target)
    1 (.normal (.object 22),supplied.heap)
  keys : supplied.heap.node 23 = some input ∧ input.ownKeys = [key "a"]
  descriptor : input.own (key "a") = some (.fresh (num 1))
  item : Get access supplied.heap 23 (key "a") (.object 23) 1 (.normal (num 1),supplied.heap)
  identity : identityResolve 22 (.object frame.target) [num 1] = some (num 1)
  miss : Get access (handlers v).world.heap 19 (key "then") (num 1) 2
    (.normal .undef,(handlers v).world.heap)
  rejected : ∀ x, emptyReject 27 .undef [x] = some .undef
  returned : deliver v = some (.object frame.receiver)

theorem consumed (v : Variant) : Consumed v := by
  refine ⟨get_iff.mpr rfl,⟨rfl,rfl⟩,rfl,get_iff.mpr rfl,rfl,get_iff.mpr ?_,fun _ => rfl,?_⟩
  · cases v <;> rfl
  · cases v <;> rfl

end JsProof.Test262.PromiseDictionaryGate

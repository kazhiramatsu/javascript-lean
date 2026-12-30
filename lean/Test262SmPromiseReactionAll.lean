import Test262SmPromiseReactionCapability
import ObjectIteratorIndexedData

/-!
Promise.all.call with an ordinary class instance as the capability value. Array iteration runs around the call to the empty then method. The element count therefore stays positive at exhaustion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto)
open PromiseSurface (ctor proto speciesKey access prototypeObject)

namespace All

def iterator := Key.symbol 3
def arrayPrototype := SmPromiseMeta.arrayPrototype
def callMethod := 27
def valuesMethod := 28
def prototype := 29
def constructorId := 30
def resolveMethod := 31
def input := Arrays.build (some arrayPrototype) 1 [some (.primitive .null)]

def ready : World :=
  let (_,h) := initial.fresh .builtIn (fn functionProto "call" 1)
  let (_,h) := h.fresh .builtIn (fn functionProto "values" 0)
  let (_,h) := h.fresh .plain {prototype := some objectProto, properties := [hidden "constructor" (.object constructorId) true]}
  let (_,h) := h.fresh .ctor (fn functionProto "" 1
      [link prototype false,hidden "resolve" (.object resolveMethod) true])
  let (_,h) := h.fresh .method (fn functionProto "resolve" 0)
  let f := (h.heap.node functionProto).getD {}
  let ar : Object := {prototype := some objectProto, properties := [(iterator,.data (.object valuesMethod) true false true)]}
  {h with heap := (h.heap.setNode arrayPrototype ar).setNode functionProto (f.put (key "call") (.data (.object callMethod) true false true))}

def array := ready.fresh .plain input
def instancePair := array.2.fresh .plain {prototype := some prototype}
def outer := functions .arrows instancePair.2

def Invoked : Prop :=
    Get access ready.heap ctor (key "all") (.object ctor) 1 (.normal (.object 19),ready.heap) ∧
    Get access ready.heap 19 (key "call") (.object 19) 2 (.normal (.object callMethod),ready.heap) ∧
    (ready.role constructorId).constructible = true ∧
    Arrays.literal (some arrayPrototype) [some (.primitive .null)] = some input ∧
    Get access array.2.heap constructorId (key "prototype") (.object constructorId) 1
      (.normal (.object prototype),array.2.heap) ∧
    Captured .arrows instancePair.2 outer.1 outer.2 ∧
    Get access outer.2.heap constructorId (key "resolve") (.object constructorId) 1
      (.normal (.object resolveMethod),outer.2.heap) ∧
    (outer.2.role resolveMethod).callable = true ∧
    Get access outer.2.heap array.1 iterator (.object array.1) 2
      (.normal (.object valuesMethod),outer.2.heap)

theorem invoked : Invoked :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl,capture _ _,
    get_iff.mpr rfl,rfl,get_iff.mpr rfl⟩

def layout : Iteration.Indexed.Layout := ⟨objectProto,arrayPrototype⟩
def cursor := Iteration.Indexed.start outer.2.heap array.1 .value
def item := Iteration.Indexed.emit layout (Iteration.Indexed.advance cursor 0)
  (.primitive .null) false

def FirstValue : Prop :=
    Iteration.Indexed.Step (Iteration.Indexed.plain layout) cursor item ∧
    Get access item.2.heap item.1 (key "done") (.object item.1) 1
      (.normal (flag false),item.2.heap) ∧
    Get access item.2.heap item.1 (key "value") (.object item.1) 1
      (.normal (.primitive .null),item.2.heap) ∧ item.2.cursor.index = 1

theorem first_value : FirstValue :=
  ⟨Iteration.Indexed.step_iff.mp rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

-- resolve ignores its argument and returns a fresh object with an
-- empty then method. No NewPromiseResolveThenableJob is involved.
structure Next where
  method : ObjectId
  receiver : ObjectId
  handler : ObjectId
  after : World

def resolve (h : World) : Next :=
  let (f,h) := h.fresh .method (fn functionProto "then" 0)
  let (o,h) := h.fresh .plain {prototype := some objectProto, properties := [(key "then",.fresh (.object f))]}
  let (handler,h) := h.fresh .builtIn (fn functionProto "" 1)
  ⟨f,o,handler,h⟩

def next := resolve {outer.2 with heap := item.2.heap}
def resumed : Iteration.Indexed.World Unit := {item.2 with heap := next.after.heap}
def exhausted := Iteration.Indexed.finish layout (Iteration.Indexed.stopped resumed)

structure Count where
  index : Nat := 0
  remaining : Nat := 1
  slots : List V := []

def Count.offer (c : Count) : Count :=
  ⟨c.index+1,c.remaining+1,c.slots ++ [.undef]⟩

def Count.finish (c : Count) := c.remaining - 1

theorem ignored_then (c : Count) :
    c.offer.index = c.index + 1 ∧ c.offer.remaining = c.remaining + 1 ∧
    c.offer.slots = c.slots ++ [.undef] ∧ c.offer.finish = c.remaining := ⟨rfl,rfl,rfl,rfl⟩

inductive Call : ObjectId → V → List V → V → Prop
  | staticMethod : Call resolveMethod (.object constructorId) [.primitive .null] (.object next.receiver)
  | noOp : Call next.method (.object next.receiver)
      [.object next.handler,.object outer.1.reject] .undef

structure Finished : Prop where
  dispatched : Call resolveMethod (.object constructorId) [.primitive .null] (.object next.receiver)
  callback : Get access next.after.heap next.receiver (key "then") (.object next.receiver) 1
    (.normal (.object next.method),next.after.heap)
  callable : (next.after.role next.method).callable = true
  supplied : Call next.method (.object next.receiver) [.object next.handler,.object outer.1.reject] .undef
  close : Iteration.Indexed.Step (Iteration.Indexed.plain layout) resumed exhausted
  done : Get access exhausted.2.heap exhausted.1 (key "done") (.object exhausted.1) 1
    (.normal (flag true),exhausted.2.heap)
  retained : exhausted.2.heap.node instancePair.1 = some {prototype := some prototype}
  count : ({} : Count).offer.finish = 1
  unresolved : ({} : Count).offer.finish ≠ 0

theorem finish : Finished :=
  ⟨.staticMethod,get_iff.mpr rfl,rfl,.noOp,Iteration.Indexed.step_iff.mp rfl,get_iff.mpr rfl,
    rfl,(ignored_then {}).2.2.2,by decide⟩

end All

end JsProof.Test262.SmPromiseReaction

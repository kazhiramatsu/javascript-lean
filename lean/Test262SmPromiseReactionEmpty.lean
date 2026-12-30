import Test262SmPromiseReactionGetV

/-!
A freshly allocated outer promise precedes GetPromiseResolve and GetIterator. Immediate exhaustion gives an empty array after a negative read of then for all and allSettled, and leaves race pending. Earlier promises, jobs and unhandled rejections are preserved.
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

namespace GetV

inductive Method where
  | all
  | settled
  | race

def Method.name : Method → String
  | .all => "all"
  | .settled => "allSettled"
  | .race => "race"

def Method.id : Method → ObjectId
  | .all => 19
  | .settled => 20
  | .race => 22

def promiseObject : Object := {prototype := some proto}
def resultArray := Arrays.build (some All.arrayPrototype) 0 []
def promised (h : Store) := h.allocate promiseObject
def done (h : Store) (n : Nat) := visit (promised h).2 n
def items (h : Store) (n : Nat) := (done h n).2.allocate resultArray
def stop (m : Method) (h : Store) (n : Nat) : Store :=
  match m with
  | .all | .settled => (items h n).2
  | .race => (done h n).2

structure Ready (h : Store) : Prop where
  number : h.node numberPrototype = some numberObject
  iterator : h.node emptyIterator = some iteratorObject
  constructorSlot : h.node ctor = some SmPromiseMeta.constructorObject
  array : h.node All.arrayPrototype = some base
  parent : h.node objectProto = some {}

theorem initial_ready : Ready ready := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem retained {h : Store} {i o} (m : Method) (n : Nat) (node : h.node i = some o) :
    (stop m h n).node i = some o := by
  have keep := untouched (promised h).2 n (Heap.allocate_preserves node promiseObject)
  cases m with
  | race => exact keep
  | _ => exact Heap.allocate_preserves keep resultArray

theorem Ready.next {h : Store} (w : Ready h) (m : Method) (n : Nat) : Ready (stop m h n) :=
  ⟨retained m n w.number,retained m n w.iterator,retained m n w.constructorSlot,
    retained m n w.array,retained m n w.parent⟩

def payload (h : Store) (n : Nat) := Async.Outcome.fulfilled (.object (items h n).1)

def after (m : Method) (h : Store) (n : Nat) (s : State) : State :=
  match m with
  | .all | .settled => s.alloc.notify s.fresh [] (payload h n)
  | .race => s.alloc

def result (m : Method) (h : Store) (n : Nat) : Async.Promise Reaction :=
  match m with
  | .all | .settled => .settled (payload h n)
  | .race => .pending []

theorem outcome (m : Method) (h : Store) (n : Nat) (s : State) :
    (after m h n s).lookup s.fresh = some (result m h n) ∧
    (after m h n s).queue = s.queue ∧ (after m h n s).unhandled = s.unhandled ∧
    ∀ i, i < s.fresh → (after m h n s).lookup i = s.lookup i := by
  cases m with
  | race => exact ⟨s.allocated,rfl,rfl,s.alloc_preserves⟩
  | _ =>
    refine ⟨s.alloc.put_here _ _,List.append_nil _,rfl,?_⟩
    intro i old
    exact Eq.trans (s.alloc.notify_preserves s.fresh i [] (payload h n) (Nat.ne_of_gt old))
      (s.alloc_preserves i old)

structure Settled (h : Store) (n : Nat) (s : State) : Prop where
  array : (items h n).2.node (items h n).1 = some resultArray
  own : resultArray.own (key "length") = some (Arrays.lengthDesc 0 true)
  thenRead : Get calls (items h n).2 (items h n).1 (key "then") (.object (items h n).1) 3
    (.normal .undef,(items h n).2)
  fulfilled : s.alloc.settle s.fresh (payload h n) =
    some (s.alloc.notify s.fresh [] (payload h n))

theorem settling {h : Store} (w : Ready h) (n : Nat) (s : State) : Settled h n s := by
  have arr := (done h n).2.node_allocate resultArray
  have protoArray := retained .all n w.array
  have protoObj := retained .all n w.parent
  exact ⟨arr,rfl,⟨_,.parent arr rfl rfl (.parent protoArray rfl rfl (.missing protoObj rfl rfl)),
    .absent⟩,Async.State.settle_pending s.allocated _ rfl⟩

structure Trip (m : Method) (h : Store) (n : Nat) (s : State) : Prop where
  method : Get calls h ctor (key m.name) (.object ctor) 1 (.normal (.object m.id),h)
  pending : s.alloc.lookup s.fresh = some (.pending [])
  resolver : Get calls (promised h).2 ctor (key "resolve") (.object ctor) 1
    (.normal (.object 24),(promised h).2)
  iterator : Visit (promised h).2 n (done h n).1 (done h n).2
  completed : match m with
    | .all | .settled => Settled h n s
    | .race => after m h n s = s.alloc
  promise : (stop m h n).node (promised h).1 = some promiseObject
  state : (after m h n s).lookup s.fresh = some (result m h n)

theorem trip {h : Store} (w : Ready h) (m : Method) (n : Nat) (s : State) : Trip m h n s := by
  have visitOk := visited (promised h).2 n (Heap.allocate_preserves w.number promiseObject)
    (Heap.allocate_preserves w.iterator promiseObject)
  have known : (promised h).2.node ctor = some SmPromiseMeta.constructorObject :=
    Heap.allocate_preserves w.constructorSlot promiseObject
  have preserve := untouched (promised h).2 n (h.node_allocate promiseObject)
  refine ⟨⟨_,.own (d := .data (.object m.id) true false true) w.constructorSlot ?_,.data⟩,
    s.allocated,⟨_,.own (d := .data (.object 24) true false true) known rfl,.data⟩,
    visitOk,?_,?_,(outcome m h n s).1⟩
  · cases m <;> rfl
  · cases m with
    | race => rfl
    | _ => exact settling w n s
  · cases m with
    | race => exact preserve
    | _ => exact Heap.allocate_preserves preserve resultArray
end GetV

end JsProof.Test262.SmPromiseReaction

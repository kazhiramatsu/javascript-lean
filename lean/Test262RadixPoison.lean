import Test262RadixRead
import Test262DataViewPrimitiveMethods

/-! The same argument is passed to each call. Throwing from valueOf
must abort even a zero or non-finite receiver's conversion. The local
argument heap keeps its own method, its prototype and all earlier
exceptions between calls. The Number projection is read-only. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.NumberRadix.Poison
open Objects Conversion
open DataViewPrimitive (Log ResultHeap Reply Hooks symbol noGetter constructorKey record ops)

def hooks : Hooks := { valueOf := some (.method .harness) }
def start := DataViewPrimitive.initial hooks
abbrev error := DataViewPrimitive.Exception.harness

structure Ready (h : ResultHeap) : Prop where
  argument : h.node 0 = some (DataViewPrimitive.receiver hooks)
  proto : h.node 1 = some DataViewPrimitive.prototype
  constructor : h.node error.prototype = some error.node

theorem initial : Ready start := ⟨rfl,rfl,rfl⟩

def first (h : ResultHeap) := record h (.get (.symbol symbol))
def second (h : ResultHeap) := record (first h) (.get valueOfKey)
def called (h : ResultHeap) := record (second h) (.invoke 3 (.object 0) [])
def after (h : ResultHeap) := ((called h).allocate error.fresh).2

theorem preserve (h : ResultHeap) (seen : h.node i = some obj) :
    (after h).node i = some obj :=
  Heap.allocate_preserves (h := called h) seen _

theorem Ready.again (ok : Ready h) : Ready (after h) :=
  ⟨preserve _ ok.argument,preserve _ ok.proto,preserve _ ok.constructor⟩

theorem missing (ok : Ready h) :
    (ops hooks).get h 0 (.symbol symbol) = some (.normal .undef,first h) := by
  refine DataViewPrimitive.read_iff.mpr ⟨h,?_,rfl⟩
  exact ⟨_,.parent ok.argument rfl rfl (.missing ok.proto rfl rfl),.absent⟩

theorem selected (ok : Ready h) :
    (ops hooks).get (first h) 0 valueOfKey = some (.normal (.object 3),second h) := by
  refine DataViewPrimitive.read_iff.mpr ⟨first h,?_,rfl⟩
  have node : (first h).node 0 = some (DataViewPrimitive.receiver hooks) := ok.argument
  exact ⟨_,.own (d := .fresh (.object 3)) node rfl,.data⟩

def thrown (h : ResultHeap) : Reply :=
  (.throwValue (.object h.nodes.length),after h)

theorem converted (ok : Ready h) :
    Exotic.Converts (ops hooks) symbol h (some .number) (.object 0) (thrown h) := by
  refine Exotic.FromObject.fallback (missing ok) rfl ?_
  exact Ordinary.thrown (.called (out := thrown h) (selected ok) rfl rfl)

abbrev Resume := Values.Number → Objects.Value → ResultHeap → Option Reply

def execute (h : ResultHeap) (x : Target) (resume : Resume) : Option Reply := do
  let .number n ← BoxedBrand.unbox .number x.heap.extra.slots x.receiver | none
  let out ← Exotic.run (ops hooks) symbol h (some .number) (.object 0)
  Objects.Outcome.bind out (resume n)

theorem abrupt (ok : Ready h) (x : Target) (resume : Resume) :
    execute h x resume = some (thrown h) := by
  rw [execute,BoxedBrand.unbox_iff.mpr (receiver x),Exotic.run_iff.mpr (converted ok)]
  rfl

theorem caught (ok : Ready h) :
    Get noGetter (after h) h.nodes.length constructorKey (.object h.nodes.length) 2
      (.normal (.object error.ctor),after h) := by
  have a : (after h).node h.nodes.length = some error.fresh :=
    Heap.node_allocate (called h) _
  exact ⟨_,.parent a rfl rfl (.own (d := .data (.object error.ctor) true false true)
    ok.again.constructor rfl),.data⟩

theorem effects (h : ResultHeap) :
    h.node h.nodes.length = none ∧
    (after h).node h.nodes.length = some error.fresh ∧
    (after h).nodes.length = h.nodes.length + 1 ∧
    (after h).extra = .invoke 3 (.object 0) [] :: .get valueOfKey ::
      .get (.symbol symbol) :: h.extra :=
  ⟨Heap.allocate_fresh h error.fresh,Heap.node_allocate (called h) error.fresh,
    by change (h.nodes ++ [error.fresh]).length = _; rw [List.length_append]; rfl,rfl⟩

end JsProof.Test262.NumberRadix.Poison

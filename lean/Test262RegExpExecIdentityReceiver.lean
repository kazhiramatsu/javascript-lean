import Test262RegExpExecFallbackRead

/-! Evaluate an object containing a global getter and a concise exec
method. Their function identities are distinct. The captured value
cannot change between method creation and the immediate call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecIdentity
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text)
open RegExpCallableResult (matchPath)
open RegExpIterator (functionPrototype)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpExecFallback (Atom Expected loop Looped looped start)
open PrimitiveHome (key)

def first (g : ObjectId) :=
  proto 0 [(key "global",.accessor (some g) none true true)]
def holder (g f : ObjectId) :=
  (first g).put execKey (.fresh (.object f))
def accessor := GeneratorMeta.fn functionPrototype "get global" 0
def method := GeneratorMeta.fn functionPrototype "exec" 1

structure Frame where
  id : ObjectId
  get : ObjectId
  fn : ObjectId
  heap : World

def make (h : World) : Frame :=
  let (i,t) := h.allocate (proto 0)
  let (g,u) := t.allocate accessor
  let v := u.setNode i (first g)
  let (f,w) := v.allocate method
  ⟨i,g,f,w.setNode i (holder g f)⟩

structure Created (h : World) (x : Frame) : Prop where
  fresh : h.node x.id = none
  evaluated : ∃ t u v w,
    h.allocate (proto 0) = (x.id,t) ∧ t.node x.get = none ∧ t.allocate accessor = (x.get,u) ∧
    v = u.setNode x.id (first x.get) ∧ v.node x.id = some (first x.get) ∧
    v.node x.fn = none ∧ v.allocate method = (x.fn,w) ∧
    x.heap = w.setNode x.id (holder x.get x.fn)
  separate : x.fn ≠ x.get
  installed : x.heap.node x.id = some (holder x.get x.fn)
  slots : (holder x.get x.fn).own (key "global") =
      some (.accessor (some x.get) none true true) ∧
    (holder x.get x.fn).own execKey = some (.fresh (.object x.fn))

theorem created (h : World) : Created h (make h) := by
  let i := h.nodes.length
  let t := (h.allocate (proto 0)).2
  let g := t.nodes.length
  let u := (t.allocate accessor).2
  let v := u.setNode i (first g)
  have base := Heap.allocate_preserves (h.node_allocate (proto 0)) accessor
  have get := Heap.node_setNode base (first g)
  have made := Heap.allocate_preserves get method
  refine ⟨h.allocate_fresh (proto 0),
    ⟨t,u,v,_,rfl,t.allocate_fresh accessor,rfl,rfl,get,v.allocate_fresh method,rfl,rfl⟩,
    ?_,Heap.node_setNode made _,rfl,rfl⟩
  have size : v.nodes.length = g+1 := by
    change (u.nodes.set i (first g)).length = t.nodes.length+1
    rw [List.length_set]
    change (t.nodes ++ [accessor]).length = t.nodes.length+1
    rw [List.length_append]; rfl
  change v.nodes.length ≠ g
  rw [size]
  exact Nat.succ_ne_self _

end JsProof.Test262.RegExpExecIdentity

import Test262TemporalJsonRenderTable

/-!
Allocate an empty target, a get function, the handler and a live
Proxy. Its get body is unreachable. The table theorem is parametric
in the argument, even for a handler that would throw immediately.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {m : Method}
  {i a : ObjectId} {x : Row} {xs : List Row} {p : Program}

def empty (r : Realm) : Object := {prototype := some r.objectProto}

def handler (r : Realm) (fn : ObjectId) :=
  (empty r).put (key "get") (.fresh (.object fn))

structure Trap where
  target : ObjectId
  fn : ObjectId
  handlerId : ObjectId
  proxy : ObjectId

def Trap.link (z : Trap) (id : ObjectId) : Proxies.Link :=
  if id = z.proxy then .live z.target z.handlerId else .ordinary

def Installed (r : Realm) (w : World S) (z : Trap) (t : World S) :=
  ∃ m n u, z.target = w.heap.nodes.length ∧ m = w.push (empty r) none ∧
    z.fn = m.heap.nodes.length ∧ n = m.push {} none ∧
    z.handlerId = n.heap.nodes.length ∧ u = n.push (handler r z.fn) none ∧
    z.proxy = u.heap.nodes.length ∧ t = u.push {} none ∧
    z.link z.proxy = .live z.target z.handlerId ∧
    Reads t.heap z.handlerId (key "get") (.object z.fn)

theorem install (r : Realm) (w : World S) :
    ∃ z t, Installed r w z t ∧ w.extendsHeap t := by
  let m := w.push (empty r) none
  let n := m.push {} none
  let u := n.push (handler r m.heap.nodes.length) none
  let z : Trap := ⟨w.heap.nodes.length,m.heap.nodes.length,n.heap.nodes.length,u.heap.nodes.length⟩
  obtain ⟨_,node,_,grow⟩ := World.push_state n (handler r z.fn) none
  have last := World.push_preserves u {} none
  refine ⟨z,_,⟨m,n,u,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩,
    World.append (World.push_preserves _ _ _)
      (World.append (World.push_preserves _ _ _) (World.append grow last))⟩
  · rw [Trap.link,ite_eq_left rfl]
  · exact IntrinsicOwn.reads (w := true) (e := true) (c := true)
      (last.2 _ _ node).1 (Object.own_put _ _ _)

def Loop (r : Realm) (f : Family) (w : World S) (xs : List Row) (u : World S) :=
  ∃ t z a, Built r f w xs a t ∧ Installed r t z u ∧
    Reads u.heap a lengthKey (.primitive (.number (.ofNat xs.length))) ∧
    Visits r f u a (.object z.proxy) 0 xs ∧ w.extendsHeap u ∧
    ∀ v, t.extendsHeap v → ∀ arg, Visits r f v a arg 0 xs

theorem loop (live : Live r .json f w) (ok : xs.all (Row.check f) = true)
    (small : xs.length ≤ Arrays.maxLength) : ∃ u, Loop r f w xs u := by
  obtain ⟨t,a,built,ext,read⟩ := table live ok small
  obtain ⟨z,u,installed,later⟩ := install r t
  obtain ⟨len,done⟩ := read u later (.object z.proxy)
  exact ⟨u,t,z,a,built,installed,len,done,World.append ext later,
    fun v add arg => (read v add arg).2⟩

end JsProof.Test262.TemporalJsonRender

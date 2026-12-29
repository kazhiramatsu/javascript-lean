import Test262IteratorClosure
import ObjectIteratorProxyResult

/-! Derived Error constructor, ordinary handler and target objects.
The result object is a distinct identity. Its proxy link is supplied
only to the proxy dispatch layer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyValue
open Objects Values
open GeneratorMeta (V key)
open IteratorPlan (staticRead static_get hidden)
open IteratorTrace (Cell Memory Response stuck root)
open IteratorClosure (realm on)
open Keyed.Constructor (doneKey)

def errorId := 13
def errorPrototype := 14
def customId := realm.nodes.length

theorem error_parent (op : Calls Cell) :
    IteratorPlan.initial.extra.errors.lookup "Error" = some errorId ∧
    Get op realm errorId (key "prototype") (.object errorId) realm.nodes.length
      (.normal (.object errorPrototype),realm) := ⟨rfl,static_get rfl op⟩

def home : Memory :=
  let ctor := IteratorPlan.ctorObject (customId+1) (some errorId)
  let proto : Object := {prototype := some errorPrototype, properties := [(key "constructor",hidden customId)]}
  ((realm.allocate ctor).2.allocate proto).2

def raise (h : Memory) : Response :=
  match IteratorTrace.instanceOf h customId with
  | some (i,t) => (.throwValue (.object i),t)
  | none => stuck h

theorem raised {h i t} (ok : raise h = (.throwValue (.object i),t)) (op : Calls Cell) :
    ∃ p, Get op h customId (key "prototype") (.object customId) h.nodes.length
      (.normal (.object p),h) ∧ h.node i = none ∧ t.node i = some {prototype := some p} := by
  rw [raise] at ok
  split at ok
  next created =>
    cases ok
    obtain ⟨p,hit,fresh,node⟩ := IteratorTrace.instanceOf_fresh created
    exact ⟨p,static_get hit op,fresh,node⟩
  · cases ok

structure Layout where
  target : ObjectId
  handler : ObjectId
  fn : ObjectId
  result : ObjectId

def layout (h : Memory) : Layout :=
  let n := h.nodes.length
  ⟨n,n+1,n+2,n+3⟩

def getKey := key "get"

def allocate (h : Memory) (done : Bool) : ObjectId × Memory :=
  let (_,h) := h.allocate {prototype := some root,properties := [(doneKey,.fresh (on done))]}
  let empty : Object := {prototype := some root}
  let (handler,h) := h.allocate empty
  let (trap,h) := h.allocate IteratorShape.ordinaryFunction
  let ready := h.setNode handler (empty.put getKey (.fresh (.object trap)))
  ready.allocate {}

theorem allocated {h d i t} (ok : allocate h d = (i,t)) : i = (layout h).result ∧
    (layout h).target ≠ i ∧ (layout h).handler ≠ i ∧ (layout h).fn ≠ i := by
  rw [allocate] at ok
  dsimp only [Heap.allocate] at ok
  injection ok with id _
  rw [← id]
  dsimp only [layout,Heap.setNode]
  simp only [List.length_set,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  exact ⟨True.intro,Nat.ne_of_lt (Nat.lt_add_of_pos_right (show 0 < 3 from by decide)),
    Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)),Nat.ne_of_lt (Nat.lt_succ_self _)⟩

end JsProof.Test262.IteratorProxyValue

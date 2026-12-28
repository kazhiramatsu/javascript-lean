import Test262RegExpSubclassRealm
import ObjectIteratorIndexedDrain

/-! Materialize the rest array and retrieve arguments through its
actual iterator. The super lookup starts at [[HomeObject]]'s parent
with the derived instance as receiver. No spread happens until the
callee is resolved. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass
open Objects
open Objects.Iteration
open StringScripts (State World proto getter)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpDot (owner layout valuesId nextId)
open IteratorObjects (iteratorKey nextKey)

def methodPath (i : ObjectId) : Lookup := ⟨i,iteratorKey,.object valuesId⟩
def nextPath (i : ObjectId) : Lookup := ⟨i,nextKey,.object nextId⟩

def start (h : World) (i : ObjectId) : Option (Indexed.World State) :=
  if (methodPath i).check h then
    let (j,t) := h.allocate (proto owner)
    if (nextPath j).check t then some (Indexed.start t i .value) else none
  else none

def Started (h : World) (i : ObjectId) (w : Indexed.World State) :=
  ∃ j t, (methodPath i).Read h ∧ h.allocate (proto owner) = (j,t) ∧ h.node j = none ∧
    (nextPath j).Read t ∧ w = Indexed.start t i .value

theorem started (ok : start h i = some w) : Started h i w := by
  unfold start at ok
  split at ok
  next found =>
    dsimp only at ok
    split at ok
    next next =>
      cases ok
      exact ⟨_,_,Lookup.read found,rfl,h.allocate_fresh (proto owner),Lookup.read next,rfl⟩
    next => cases ok
  next => cases ok

def spread (h : World) (i : ObjectId) (args : List Objects.Value) : Option World := do
  let w ← start h i
  let (values,z) ← Indexed.collect (Indexed.plain layout) (args.length+1) w
  if values = args then return z.heap
  none

def Spread (h : World) (i : ObjectId) (args : List Objects.Value) (t : World) :=
  ∃ w z, Started h i w ∧ Indexed.Collected (Indexed.plain layout) w args z ∧ t = z.heap

theorem forwarded (ok : spread h i args = some t) : Spread h i args t := by
  obtain ⟨w,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,ran,last⟩ := Assign.bind_some_iff.mp rest
  dsimp only at last
  split at last
  next same => cases same;cases last;exact ⟨w,_,started ready,(Indexed.collected ran).1,rfl⟩
  next => cases last

def rest (h : World) (args : List Objects.Value) := do
  let a ← Arrays.literal (some 1) (args.map some)
  return h.allocate a

def Rest (h : World) (args : List Objects.Value) (i : ObjectId) (u : World) :=
  ∃ a, Arrays.literal (some 1) (args.map some) = some a ∧
    h.allocate a = (i,u) ∧ h.node i = none ∧ u.node i = some a

theorem packed (ok : rest h args = some (i,u)) : Rest h args i u := by
  obtain ⟨a,hit,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨a,hit,rfl,h.allocate_fresh a,h.node_allocate a⟩

def callee (h : World) (rid : ObjectId) (args : List Objects.Value) : Option World := do
  let (i,t) ← rest h args
  if resolve t symbolPath then
    let o ← t.node home
    if o.prototype = some StringFlags.prototype then
      let (.normal (.object f),u) ←
        get getter t StringFlags.prototype StringFlags.replacementKey (.object rid) 3 | none
      if f = StringFlags.replace then spread u i args else none
    else none
  else none

structure Callee (h : World) (rid : ObjectId) (args : List Objects.Value) (t : World) : Prop where
  forwarded : ∃ i u o v, Rest h args i u ∧ Resolved u symbolPath ∧
    u.node home = some o ∧ o.prototype = some StringFlags.prototype ∧
    Get getter u StringFlags.prototype StringFlags.replacementKey (.object rid) 3
      (.normal (.object StringFlags.replace),v) ∧ Spread v i args t

theorem resolved_super (ok : callee h rid args = some t) : Callee h rid args t := by
  obtain ⟨⟨i,u⟩,fresh,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next key =>
    obtain ⟨o,node,lookup⟩ := Assign.bind_some_iff.mp more
    split at lookup
    next parent =>
      obtain ⟨_,got,tail⟩ := Assign.bind_some_iff.mp lookup
      split at tail
      next =>
        split at tail
        next same =>
          cases same
          exact ⟨i,u,o,_,packed fresh,resolved key,node,parent,get_iff.mpr got,forwarded tail⟩
        next => cases tail
      next => cases tail
    next => cases lookup
  next => cases more

end JsProof.Test262.RegExpSubclass

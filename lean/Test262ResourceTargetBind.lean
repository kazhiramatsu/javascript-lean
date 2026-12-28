import Test262ResourceTargetEdit

/-! Bound constructors do not acquire the ordinary function's own
prototype property. The getter descriptor is applied to the fresh
bound function and checked by ordinary descriptor validation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

structure Bound where
  id : ObjectId
  get : ObjectId

def Bound.fields (b : Bound) : Properties.Fields := {getter := some (some b.get)}

def attach (b : Bound) (h : World) : Option World := do
  let o ← h.node b.id
  guard (o.own (key "prototype")).isNone
  guard (callable h b.get)
  let next ← Properties.define o (key "prototype") b.fields
  return h.setNode b.id next

theorem attached {b h t} (ok : attach b h = some t) :
    ∃ o next, h.node b.id = some o ∧ o.own (key "prototype") = none ∧ callable h b.get = true ∧
      Properties.Applied o (key "prototype") b.fields next ∧
      t = h.setNode b.id next ∧ t.node b.id = some next := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,free,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨next,set,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨o,next,node,Option.isNone_iff_eq_none.mp (gate.mp free),gate.mp call,
    Properties.define_iff.mp set,rfl,Heap.node_setNode node _⟩

def bindCtor (k : Family) (h : World) : Option (Bound × World) := do
  let (i,t) := allocateCtor h 1 0 true
  guard (load k t i "bind" = some (.object 33))
  let (id,t) := makeFunction false t
  let t ← GlobalVar.place 2 t (key "newTarget") (.object id)
  guard (load k t 2 "Object" = some (.object 15))
  guard (load k t 15 "defineProperty" = some (.object 32))
  guard (load k t 2 "newTarget" = some (.object id))
  let (desc,t) := t.allocate plain
  let (g,t) := makeFunction false t
  let t := t.setNode desc (plain.put (key "get") (.fresh (.object g)))
  guard (load k t desc "get" = some (.object g))
  let b : Bound := ⟨id,g⟩
  return (b,← attach b t)

def getter (k : Family) (fail : Bool) (h : World) : Option (Outcome Slots V) := do
  if fail then
    guard (load k h 2 "calls" = some (num 0))
    let t ← write k h 2 "calls" (num 1)
    guard (load k t 2 "Test262Error" = some (.object 34))
    guard (load k t 34 "prototype" = some (.object 35))
    let (e,u) := ResourcePromise.makeError 35 t
    return (.throwValue (.object e),u)
  guard (load k h 2 "Array" = some (.object 30))
  return (.normal (← load k h 30 "prototype"),h)

def Bound.call (b : Bound) (k : Family) (fail : Bool) : Calls Slots :=
  fun g this args h =>
    if g = b.get ∧ this = .object b.id ∧ args = [] then
      (getter k fail h).getD (.typeError,h)
    else (.typeError,h)

def Bound.target (b : Bound) (k : Family) (fail : Bool) : Target :=
  ⟨b.id,localRealm,b.call k fail⟩

theorem ran {b : Bound} {k fail h result} (ok : getter k fail h = some result) :
    b.call k fail b.get (.object b.id) [] h = result := by
  unfold Bound.call
  rw [ite_eq_left ⟨rfl,rfl,rfl⟩,ok]
  rfl

theorem side_effect {k h e u} (ok : getter k true h = some (.throwValue (.object e),u)) :
    Reads k h 2 "calls" (num 0) ∧ ∃ t,
      Objects.Set (calls k) h 2 (key "calls") (num 1) (.object 2) 1 (.normal true,t) ∧
      Reads k t 2 "Test262Error" (.object 34) ∧ Reads k t 34 "prototype" (.object 35) ∧
      ResourcePromise.makeError 35 t = (e,u) ∧ t.node e = none ∧
      u.node e = some {prototype := some 35} ∧ u.extra.stacks = t.extra.stacks := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,w,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,proto,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨load_iff.mp (gate.mp read),t,written w,load_iff.mp (gate.mp ctor),
    load_iff.mp (gate.mp proto),rfl,t.allocate_fresh {prototype := some 35},t.node_allocate {prototype := some 35},rfl⟩

end JsProof.Test262.ResourceNewTarget

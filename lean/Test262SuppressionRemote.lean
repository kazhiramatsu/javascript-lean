import Test262SuppressionProxy
import Test262ResourceTargetEdit

/-! Each reassignment affects the prototype read by the next construction. An empty function created by the other realm retains that realm. The fallback prototype belongs to its SuppressedError intrinsic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open ResourceNewTarget (allocateCtor write)

def foreignRealm : ConstructorRealm.Realm := ⟨48,49⟩

def abroad : World :=
  let gl := ((realm.node 2).getD {}).put (key "$262") (fixed (.object 56))
  let t := realm.setNode 2 gl
  let base : Object := {prototype := some 48}
  let fn : Object := {prototype := some 49}
  let ctor : Object := {prototype := some 52}
  let g := (base.put (key "Function") (native 51)).put (key "SuppressedError") (native 54)
  let d := {t.extra.store with functions := [49,51,52,54,57] ++ t.extra.store.functions}
  { nodes := t.nodes ++ [{},base,g,fn.put (key "prototype") (fixed (.object 49)),
      fn.put (key "prototype") (fixed (.object 53)),base.put (key "constructor") (native 52),
      ctor.put (key "prototype") (fixed (.object 55)),holder 54 53,
      plain.put (key "createRealm") (native 57),ResourceStack.fn,plain.put (key "global") (fixed (.object 50))]
    extra := {t.extra with store := d} }

def foreignOps (h : World) (target : ObjectId) : Ops :=
  let base := ordinary h
  let location := fun i => if i = target then some foreignRealm else none
  {base with target := {base.target with realm := location}
             fallback := fun r => if r.objectPrototype = 48 then 55 else 39}

theorem foreign_default :
    read realm 2 "$262" = some .undef ∧ read abroad 56 "createRealm" = some (.object 57) ∧
    read abroad 58 "global" = some (.object 50) ∧ read abroad 50 "Function" = some (.object 51) ∧
    read abroad 50 "SuppressedError" = some (.object 54) ∧
    read abroad 54 "prototype" = some (.object 55) ∧
    (foreignOps abroad 59).fallback foreignRealm = 55 ∧
    (foreignOps abroad 59).fallback ResourceNewTarget.localRealm = 39 ∧
    (55 : Nat) ≠ 39 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

def openRealm : Option (ObjectId × World) := do
  let h ← ResourceStack.declare ["other","newTarget","err"] abroad
  expect h 2 "$262" (.object 56)
  expect h 56 "createRealm" (.object 57)
  expect h 58 "global" (.object 50)
  let t ← bindVar h "other" (.object 50)
  expect t 50 "Function" (.object 51)
  let (id,u) := allocateCtor t 49 48 true
  return (id,← bindVar u "newTarget" (.object id))

def restricted (h : World) : Message → Option (V × World)
  | .literal v => do
    guard (ResourceNewTarget.nonObject v)
    if v = .undef then expect h 2 "undefined" .undef
    return (v,h)
  | .symbol => symbol h
  | _ => none

def reflectOne (h : World) (target : ObjectId) : Option (ObjectId × World) := do
  reflect h
  let (arg,t) := h.allocate (Arrays.build (some 31) 0 [])
  let (args,t) := t.allocate (Arrays.build (some 31) 1 [some (.object arg)])
  expect t 2 "newTarget" (.object target)
  guard (callable t target)
  expect t args "length" (num 1)
  expect t args "0" (.object arg)
  create (foreignOps t target) (some target) {error := .object arg} t

def remoteStep (target : ObjectId) (h : World) (entry : Message) : Option World := do
  expect h 2 "newTarget" (.object target)
  let (v,t) ← restricted h entry
  let t ← write .sync t target "prototype" v
  let (i,t) ← reflectOne t target
  let t ← write .sync t 2 "err" (.object i)
  expect t 2 "err" (.object i)
  let proto ← ResourceConstruct.parent .sync t i
  expect t 2 "other" (.object 50)
  expect t 50 "SuppressedError" (.object 54)
  expect t 54 "prototype" proto
  return t

theorem remote_effect {id h entry t} (ok : remoteStep id h entry = some t) :
    ∃ v a b i u p, restricted h entry = some (v,a) ∧
      Objects.Set calls a id (key "prototype") v (.object id) 1 (.normal true,b) ∧
      reflectOne b id = some (i,u) ∧
      Objects.Set calls u 2 (key "err") (.object i) (.object 2) 1 (.normal true,t) ∧
      ResourceConstruct.parent .sync t i = some p ∧ Reads .sync t 54 "prototype" p := by
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,a⟩,rhs,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨b,w,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨i,u⟩,made,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨z,set,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨p,proto,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,get,last⟩ := Assign.bind_some_iff.mp r
  cases last
  exact ⟨v,a,b,i,u,p,rhs,ResourceNewTarget.written w,made,ResourceNewTarget.written set,proto,expected get⟩

def remote (xs : List Message) : Option World := do
  let (id,t) ← openRealm
  xs.foldlM (remoteStep id) t

end JsProof.Test262.Suppression

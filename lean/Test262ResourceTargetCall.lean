import Test262ResourceTargetRealm

/-! Evaluation of Reflect.construct with an empty arguments list.
The two argument reads precede the array allocation and newTarget
read. The computed prototype is compared with an independent lookup
after the result is stored on the Script global. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def expect (k : Family) (h : World) : Expected → Option V
  | .here => do
    guard (load k h 2 k.name = some (.object 3))
    load k h 3 "prototype"
  | .away => do
    guard (load k h 2 "other" = some (.object 38))
    guard (load k h 38 k.name = some (.object 40))
    load k h 40 "prototype"
  | .object => do
    guard (load k h 2 "Object" = some (.object 15))
    load k h 15 "prototype"
  | .array => do
    guard (load k h 2 "Array" = some (.object 30))
    load k h 30 "prototype"

def emptyArgs : Object :=
  {prototype := some 31
   properties := [(key "length",.data (num 0) true false false)]}

def arguments (k : Family) (h : World) (name : String) (id : ObjectId) : Option World := do
  guard (load k h 2 "Reflect" = some (.object 28))
  guard (load k h 28 "construct" = some (.object 29))
  guard (load k h 2 k.name = some (.object 3))
  let (i,t) := h.allocate emptyArgs
  guard (load k t 2 name = some (.object id))
  guard (callable t id)
  guard (load k t i "length" = some (num 0))
  return t

theorem prepared {k h name id t} (ok : arguments k h name id = some t) :
    Reads k h 2 "Reflect" (.object 28) ∧ Reads k h 28 "construct" (.object 29) ∧
    Reads k h 2 k.name (.object 3) ∧ t = (h.allocate emptyArgs).2 ∧
    Reads k t 2 name (.object id) ∧ callable t id = true ∧
    Reads k t (h.allocate emptyArgs).1 "length" (num 0) := by
  obtain ⟨_,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,c,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,d,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,e,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,f,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨load_iff.mp (gate.mp a),load_iff.mp (gate.mp b),load_iff.mp (gate.mp c),
    rfl,load_iff.mp (gate.mp d),gate.mp e,load_iff.mp (gate.mp f)⟩

def publish (k : Family) (i : ObjectId) (h : World) (p : Expected) : Option World := do
  let t ← write k h 2 "stack" (.object i)
  guard (load k t 2 "stack" = some (.object i))
  let actual ← ResourceConstruct.parent k t i
  let required ← expect k t p
  guard (actual = required)
  return t

theorem published {k i h p t} (ok : publish k i h p = some t) :
    Objects.Set (calls k) h 2 (key "stack") (.object i) (.object 2) 1 (.normal true,t) ∧
    Reads k t 2 "stack" (.object i) ∧
    ∃ v, ResourceConstruct.parent k t i = some v ∧ expect k t p = some v := by
  obtain ⟨u,w,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,r,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v',want,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,eq,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  cases gate.mp eq
  exact ⟨written w,load_iff.mp (gate.mp r),v,got,want⟩

def construct (k : Family) (h : World) (target : Target) (p : Expected) : Option World := do
  let (.normal i,u) ← Resources.construct (target.ops h) k defaultProto (some target.id) h | none
  publish k i u p

theorem allocated {k h target p u} (ok : construct k h target p = some u) :
    ∃ i t, Resources.Constructed (target.ops h) k defaultProto target.id h (.normal i,t) ∧
      publish k i t p = some u := by
  obtain ⟨⟨result,t⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | normal i => exact ⟨i,t,Resources.construct_iff.mp call,rest⟩
  | _ => cases rest

end JsProof.Test262.ResourceNewTarget

import Test262ResourceTargetAccess

/-! The empty derived constructor delegates to the base [[Construct]]
with the subclass as newTarget. Calling the inherited move method
uses the original intrinsic prototype when allocating the result.
The class binding is lexical and does not add a global property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def derive (k : Family) : Option (ObjectId × ObjectId × World) := do
  let h ← declare ["stack1","stack2"] (start k)
  guard (load k h 2 k.name = some (.object 3))
  guard (load k h 3 "prototype" = some (.object 4))
  let (sub,t) := allocateCtor h 3 4 false
  let target : Target := ⟨sub,localRealm,calls k⟩
  let (.normal i,u) ← Resources.construct (target.ops t) k defaultProto (some sub) t | none
  let w ← GlobalVar.place 2 u (key "stack1") (.object i)
  return (sub,i,w)

theorem delegated (k : Family) :
    ∃ sub i t proto, derive k = some (sub,i,t) ∧
      load k t 2 ("My" ++ k.name) = some .undef ∧
      load k t sub "prototype" = some (.object proto) ∧
      t.node i = some {prototype := some proto} ∧ proto ≠ 4 ∧
      t.node proto = some (({prototype := some 4} : Object).put (key "constructor") (native sub)) ∧
      t.extra.stacks i = some (k,.pending []) ∧ load k t i "move" = some (.object 7) := by
  cases k <;> exact ⟨_,_,_,37,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl⟩

def testSub (k : Family) (h : World) (sub : ObjectId) : Option Bool := do
  let i ← ref k ⟨h,3⟩ "stack2"
  let .object proto ← load k h sub "prototype" | none
  let o ← h.node i
  Prototypes.walk h proto o.prototype h.nodes.length

theorem outside {k h sub} (ok : testSub k h sub = some false) :
    ∃ i p o, Reads k h 2 "stack2" (.object i) ∧ Reads k h sub "prototype" (.object p) ∧
      h.node i = some o ∧ ¬ Prototypes.leads h o.prototype p := by
  obtain ⟨i,r,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,get,rest⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | object p =>
    obtain ⟨o,node,walk⟩ := Assign.bind_some_iff.mp rest
    refine ⟨i,p,o,ref_iff.mp r,load_iff.mp get,node,?_⟩
    intro yes
    cases (Prototypes.walk_iff walk).mpr yes
  | _ => cases rest

def inheritedMove (k : Family) : Option (ObjectId × ObjectId × ObjectId × World) := do
  let (sub,i,h) ← derive k
  guard (load k h 2 "stack1" = some (.object i))
  guard (load k h i "move" = some (.object 7))
  let (.ok j,u) := Resources.move k 4 (.object i) h | none
  let t ← GlobalVar.place 2 u (key "stack2") (.object j)
  return (sub,i,j,t)

theorem transferred (k : Family) :
    ∃ sub i j h t, derive k = some (sub,i,h) ∧ inheritedMove k = some (sub,i,j,t) ∧ i ≠ j ∧
      h.node j = none ∧ t.node j = some {prototype := some 4} ∧
      t.extra.stacks i = some (k,.disposed) ∧ t.extra.stacks j = some (k,.pending []) ∧
      isInstance k ⟨t,3⟩ "stack2" = some true ∧ testSub k t sub = some false := by
  cases k <;> exact ⟨_,_,_,_,_,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

def subclass (k : Family) (base derived : Bool) : Option World := do
  let (sub,_,_,h) ← inheritedMove k
  guard (isInstance k ⟨h,3⟩ "stack2" = some base)
  guard (testSub k h sub = some derived)
  return h

theorem instances {k a b t} (ok : subclass k a b = some t) :
    a = true ∧ b = false ∧
    ∃ sub i j h, derive k = some (sub,i,h) ∧ inheritedMove k = some (sub,i,j,t) ∧
      i ≠ j ∧ h.node j = none ∧ t.node j = some {prototype := some 4} ∧
      t.extra.stacks i = some (k,.disposed) ∧ t.extra.stacks j = some (k,.pending []) ∧
      isInstance k ⟨t,3⟩ "stack2" = some true ∧ testSub k t sub = some false := by
  obtain ⟨sub,i,j,h,u,d,m,neq,free,node,first,second,base,derived⟩ := transferred k
  obtain ⟨tuple,move,rest⟩ := Assign.bind_some_iff.mp ok
  rw [m] at move
  cases move
  obtain ⟨_,aTest,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,bTest,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have ae := gate.mp aTest
  have be := gate.mp bTest
  rw [base] at ae
  rw [derived] at be
  exact ⟨(Option.some.inj ae).symm,(Option.some.inj be).symm,sub,i,j,h,d,m,neq,free,node,
    first,second,base,derived⟩

end JsProof.Test262.ResourceNewTarget

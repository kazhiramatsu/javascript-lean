import Test262ResourceTargetBind

/-! With an own accessor, the ordinary Get proof contains exactly
one invocation with the bound constructor itself as the receiver.
A throw carries the updated global and bypasses stack allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def Bound.own (b : Bound) (h : World) : Option Unit := do
  let o ← h.node b.id
  guard (o.own (key "prototype") = some (.accessor (some b.get) none false false))
  guard (0 < h.nodes.length)

theorem own_access {b : Bound} {h k fail result} (hit : b.own h = some ())
    (body : getter k fail h = some result) :
    Get (b.call k fail) h b.id ConstructorRealm.protoKey (.object b.id) h.nodes.length result := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨_,test,last⟩ := Assign.bind_some_iff.mp rest
  have pos : 0 < h.nodes.length := gate.mp last
  rw [← ran (b := b) body]
  cases n : h.nodes.length with
  | zero => rw [n] at pos; exact False.elim (Nat.lt_irrefl _ pos)
  | succ n =>
    refine ⟨some ⟨b.id,.accessor (some b.get) none false false⟩,.own node (gate.mp test),?_⟩
    exact Read.getter

def custom (k : Family) (first second : Expected) : Option World := do
  let h ← declare ["stack","newTarget"] (start k)
  let h ← arguments k h "Object" 15
  let t ← construct k h ⟨15,localRealm,calls k⟩ first
  let (b,u) ← bindCtor k t
  let h ← arguments k u "newTarget" b.id
  b.own h
  construct k h (b.target k false) second

theorem custom_result {k p q u} (ok : custom k p q = some u) :
    ∃ t i a g b w h j r,
      Resources.Constructed (Target.ops ⟨15,localRealm,calls k⟩ t) k defaultProto 15 t (.normal i,a) ∧
      publish k i a p = some g ∧ bindCtor k g = some (b,w) ∧
      arguments k w "newTarget" b.id = some h ∧ b.own h = some () ∧
      Resources.Constructed ((b.target k false).ops h) k defaultProto b.id h (.normal j,r) ∧
      publish k j r q = some u := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨g,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨b,w⟩,binding,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,args,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,own,second⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,a,built,check⟩ := allocated first
  obtain ⟨j,r,result,test⟩ := allocated second
  exact ⟨t,i,a,g,b,w,h,j,r,built,check,binding,args,own,result,test⟩

def beginThrow (k : Family) : Option (Bound × World) := do
  let h ← declare ["calls","newTarget"] (start k)
  let h ← GlobalVar.place 2 h (key "calls") (num 0)
  let (b,u) ← bindCtor k h
  guard (load k u 2 "Test262Error" = some (.object 34))
  let t := (makeFunction false u).2
  let h ← arguments k t "newTarget" b.id
  b.own h
  return (b,h)

def abrupt (k : Family) (count : Nat) : Option World := do
  let (b,h) ← beginThrow k
  let (.throwValue (.object e),t) ←
    Resources.construct ((b.target k true).ops h) k defaultProto (some b.id) h | none
  guard (load k t e "constructor" = some (.object 34))
  guard (load k t 2 "calls" = some (num count))
  return t

theorem throwing (k : Family) :
    ∃ b h e t, beginThrow k = some (b,h) ∧ b.own h = some () ∧
      getter k true h = some (.throwValue (.object e),t) ∧
      load k t 2 "calls" = some (num 1) ∧ load k t e "constructor" = some (.object 34) := by
  cases k <;> exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩

theorem interrupted {k n u} (ok : abrupt k n = some u) :
    ∃ b h e, beginThrow k = some (b,h) ∧ b.own h = some () ∧
      getter k true h = some (.throwValue (.object e),u) ∧
      Resources.Constructed ((b.target k true).ops h) k defaultProto b.id h (.throwValue (.object e),u) ∧
      Reads k u e "constructor" (.object 34) ∧ Reads k u 2 "calls" (num 1) ∧
      Reads k u 2 "calls" (num n) := by
  obtain ⟨b,h,e,t,start,own,body,count,ctor⟩ := throwing k
  let op := (b.target k true).ops h
  have result := Resources.interrupted (op := op) (own_access own body) k defaultProto
  rw [abrupt,start] at ok
  simp only [Option.bind_eq_bind,Option.bind_some] at ok
  dsimp only [op] at result
  rw [result] at ok
  simp only [Option.bind_some] at ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,asserted,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨b,h,e,start,own,body,Resources.construct_iff.mp result,load_iff.mp ctor,
    load_iff.mp count,load_iff.mp (gate.mp asserted)⟩

end JsProof.Test262.ResourceNewTarget

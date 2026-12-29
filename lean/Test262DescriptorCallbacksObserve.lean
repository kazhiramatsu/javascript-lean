import Test262DescriptorCallbacksInstall

/-! Only scalar property keys and scalar or named arguments are admitted.
Retrieve a member with the original receiver, including when the result
is used solely by typeof. A failed Set is outside the shared two-mode
success fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCallbacks
open Objects
open DescriptorScripts (Store State V)
abbrev Expression := DescriptorScripts.Expr

def property (h : Store) (x : String) (e : Expression) : Option (ObjectId × Key) := do
  let .scalar s := e | none
  let k ← DescriptorScripts.propertyKey h (← DescriptorScripts.scalarValue s)
  return (← target h x k,k)

def member (fs : Methods) (h : Store) (x : String) (e : Expression) : Option (V × Store) := do
  let (i,k) ← property h x e
  let (.normal v,t) ← Objects.get (calls fs) h i k (.object i) h.nodes.length | none
  return (v,t)

def Member (fs : Methods) (h : Store) (x : String) (e : Expression) (v : V) (t : Store) :=
  ∃ i k, property h x e = some (i,k) ∧
    Objects.Get (calls fs) h i k (.object i) h.nodes.length (.normal v,t)

theorem member_iff {fs : Methods} {h t : Store} {x : String} {e : Expression} {v : V} :
    member fs h x e = some (v,t) ↔ Member fs h x e v t := by
  constructor
  · intro ok
    obtain ⟨⟨i,k⟩,key,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,u⟩,found,out⟩ := Assign.bind_some_iff.mp more
    cases c <;> cases out
    exact ⟨i,k,key,Objects.get_iff.mpr found⟩
  · rintro ⟨i,k,key,found⟩
    exact Assign.bind_some_iff.mpr ⟨(i,k),key,
      Assign.bind_some_iff.mpr ⟨(.normal v,t),Objects.get_iff.mp found,rfl⟩⟩

def observe (fs : Methods) (h : Store) : Expression → Option (V × Store)
  | .member (.name x) key => member fs h x key
  | .typeOf e => do
    let (v,t) ← observe fs h e
    return (.primitive (.text (Assignments.ascii (DescriptorScripts.typeofValue t v))),t)
  | other => DescriptorScripts.checkValue h other

def Observed (fs : Methods) (h : Store) (v : V) (t : Store) : Expression → Prop
  | .member (.name x) key => Member fs h x key v t
  | .typeOf e => ∃ a, Observed fs h a t e ∧
      v = .primitive (.text (Assignments.ascii (DescriptorScripts.typeofValue t a)))
  | other => DescriptorScripts.checkValue h other = some (v,t)

theorem observe_iff {fs : Methods} {h t : Store} {e : Expression} {v : V} :
    observe fs h e = some (v,t) ↔ Observed fs h v t e := by
  induction e generalizing v with
  | member base key _ _ =>
    cases base with
    | name => exact member_iff
    | _ => exact Iff.rfl
  | typeOf e ih =>
    rw [observe,Observed]
    constructor
    · intro ok
      obtain ⟨⟨a,u⟩,readIt,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact ⟨a,ih.mp readIt,rfl⟩
    · rintro ⟨a,readIt,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨(a,t),ih.mpr readIt,rfl⟩
  | _ => exact Iff.rfl

def assign (w : World) (x : String) (key rhs : Expression) : Option World := do
  let (i,k) ← property w.heap x key
  let (v,h) ← DescriptorScripts.checkValue w.heap rhs
  let (.normal true,t) ← Objects.set (calls w.methods) h i k v (.object i) h.nodes.length | none
  return ⟨t,w.methods⟩

def Assigned (w : World) (x : String) (key rhs : Expression) (r : World) :=
  ∃ i k v h t, property w.heap x key = some (i,k) ∧
    DescriptorScripts.checkValue w.heap rhs = some (v,h) ∧
    Objects.Set (calls w.methods) h i k v (.object i) h.nodes.length (.normal true,t) ∧
    r = ⟨t,w.methods⟩

theorem assigned_iff {w r : World} {x : String} {key rhs : Expression} :
    assign w x key rhs = some r ↔ Assigned w x key rhs r := by
  constructor
  · intro ok
    obtain ⟨⟨i,k⟩,got,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,h⟩,value,after⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨c,t⟩,done,eq⟩ := Assign.bind_some_iff.mp after
    cases c with
    | normal b =>
      cases b <;> cases eq
      exact ⟨i,k,v,h,t,got,value,Objects.set_iff.mpr done,rfl⟩
    | _ => cases eq
  · rintro ⟨i,k,v,h,t,got,value,done,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨(i,k),got,Assign.bind_some_iff.mpr
      ⟨(v,h),value,Assign.bind_some_iff.mpr ⟨(.normal true,t),Objects.set_iff.mp done,rfl⟩⟩⟩

end JsProof.Test262.DescriptorCallbacks

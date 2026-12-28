import ObjectGlobalBindingRules

/-! ECMA-262 (2025) §§9.1.1.4, 16.1.7. Generalize the Script cell
rules from Test262StringGlobalEnv to any ordinary global receiver.
An environment reference to a Script var gives no implicit this
even though its own data property lives on the global object. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.GlobalVar
open TopLevel

variable {S : Type}

def env (o : Object) : Env := {target := o}

def introduce (idx : ObjectId) (h : Heap S) (k : Key) : Option (Heap S) := do
  let o ← h.node idx
  guard ((o.own k).isNone && o.extensible)
  return h.setNode idx (o.put k (varProperty .undef))

def place (idx : ObjectId) (h : Heap S) (k : Key) (v : Objects.Value) : Option (Heap S) := do
  let o ← h.node idx
  guard (o.own k = some (varProperty .undef))
  return h.setNode idx (o.put k (varProperty v))

def Introduced (idx : ObjectId) (strict : Bool) (h : Heap S) (k : Key) (t : Heap S) :=
  ∃ o next, h.node idx = some o ∧ o.own k = none ∧ o.extensible = true ∧
    (env o).declare (.script strict) k .variable = some next ∧
    t = h.setNode idx next.target ∧ t.node idx = some next.target ∧
    next.read (.script strict) k = some .undef ∧ next.target.own k = some (varProperty .undef)

def Placed (idx : ObjectId) (getter : Calls S) (strict : Bool) (h : Heap S) (k : Key) (v : Objects.Value) (t : Heap S) :=
  ∃ o next, h.node idx = some o ∧ o.own k = some (varProperty .undef) ∧
    (env o).assign (.script strict) k v = some next ∧
    Set getter h idx k v (.object idx) 1 (.normal true,t) ∧
    t.node idx = some next.target ∧ next.read (.script strict) k = some v ∧
    Get getter t idx k (.object idx) 1 (.normal v,t)

variable {idx : ObjectId} {h t : Heap S}

theorem introduced (ok : introduce idx h k = some t) (strict : Bool) : Introduced idx strict h k t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  cases absent : o.own k with
  | some => rw [absent] at rest;cases rest
  | none =>
    cases ext : o.extensible <;> rw [absent,ext] at rest <;> cases rest
    exact ⟨o,globalWrite (env o) k .undef,node,absent,ext,
      declare_script rfl absent ext strict,rfl,Heap.node_setNode node _,
      read_script rfl strict _,Object.own_put ..⟩

theorem placed (getter : Calls S) (ok : place idx h k v = some t) (strict : Bool) : Placed idx getter strict h k v t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  by_cases slot : o.own k = some (varProperty .undef)
  · simp only [guard,slot,ite_true] at rest
    cases rest
    have made := Heap.node_setNode node (o.put k (varProperty v))
    refine ⟨o,globalWrite (env o) k v,node,slot,?_,
      (own_operations getter node _ slot v).2,made,read_script rfl strict v,
      (own_operations getter made v (Object.own_put ..) .undef).1⟩
    simp only [env,Env.assign,TopLevel.find,slot,varProperty,globalWrite]
  · simp only [guard,slot,ite_false] at rest
    cases rest

def bare (e : Env) (k : Key) (strict : Bool) :=
  (e.read (.script strict) k).map (fun v => (v,Value.undef))

theorem Placed.detached (ok : Placed idx getter strict h k v t) :
    ∃ o, t.node idx = some o ∧ bare (env o) k strict = some (v,.undef) := by
  obtain ⟨o,next,node,slot,set,_,made,read,_⟩ := ok
  simp only [env,Env.assign,TopLevel.find,slot,varProperty] at set
  cases set
  exact ⟨_,made,by rw [bare];exact congrArg (Option.map (fun x => (x,Value.undef))) read⟩

end JsProof.Objects.GlobalVar

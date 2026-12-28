import ObjectGlobalVar

/-! An initialized script var retains its reference while an
expression allocates more objects. Repeated assignment must read
the prior value from the same own writable property. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.GlobalVar
open TopLevel

variable {S : Type} {h t : Heap S}

def write (idx : ObjectId) (h : Heap S) (k : Key) (old v : Value) : Option (Heap S) := do
  let o ← h.node idx
  guard (o.own k = some (varProperty old))
  return h.setNode idx (o.put k (varProperty v))

def Assigned (idx : ObjectId) (getter : Calls S) (strict : Bool) (h : Heap S)
    (k : Key) (old v : Value) (t : Heap S) :=
  ∃ o next, h.node idx = some o ∧ o.own k = some (varProperty old) ∧
    (env o).assign (.script strict) k v = some next ∧
    Set getter h idx k v (.object idx) 1 (.normal true,t) ∧
    t.node idx = some next.target ∧ next.read (.script strict) k = some v ∧
    Get getter t idx k (.object idx) 1 (.normal v,t)

theorem assigned (getter : Calls S) (ok : write idx h k old v = some t) (strict : Bool) :
    Assigned idx getter strict h k old v t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  by_cases slot : o.own k = some (varProperty old)
  · simp only [guard,slot,ite_true] at rest
    cases rest
    have made := Heap.node_setNode node (o.put k (varProperty v))
    refine ⟨o,globalWrite (env o) k v,node,slot,?_,
      (own_operations getter node _ slot v).2,made,read_script rfl strict v,
      (own_operations getter made v (Object.own_put ..) .undef).1⟩
    simp only [env,Env.assign,TopLevel.find,slot,varProperty,globalWrite]
  · simp only [guard,slot,ite_false] at rest
    cases rest

theorem first : write idx h k .undef v = place idx h k v := rfl

end JsProof.Objects.GlobalVar

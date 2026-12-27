import Test262StringOverride
import ObjectGlobalBindingRules

/-! Script var declarations on the ordinary global object. A new own
binding shadows an inherited property before initializer evaluation.
The environment and ordinary receiver operations share one object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringGlobal
open Objects
open Objects.TopLevel
open StringScripts (World getter)
abbrev start := StringOverride.initial
abbrev name := Conversion.toStringKey

theorem fresh_global :
    (∃ o, start.node 36 = some o ∧ o.extensible = true ∧ o.own name = none) ∧
    Search start 36 name 3 (some ⟨0,.data (.object 3) true false true⟩) ∧
    Get getter start 36 name (.object 36) 3 (.normal (.object 3),start) :=
  ⟨⟨_,rfl,rfl,rfl⟩,search_iff.mpr rfl,get_iff.mpr rfl⟩

def env (o : Object) : Env := {target := o}

def introduce (h : World) (k : Key) : Option World := do
  let o ← h.node 36
  guard ((o.own k).isNone && o.extensible)
  return h.setNode 36 (o.put k (varProperty .undef))

def place (h : World) (k : Key) (v : Objects.Value) : Option World := do
  let o ← h.node 36
  guard (o.own k = some (varProperty .undef))
  return h.setNode 36 (o.put k (varProperty v))

def Introduced (strict : Bool) (h : World) (k : Key) (t : World) :=
  ∃ o next, h.node 36 = some o ∧ o.own k = none ∧ o.extensible = true ∧
    (env o).declare (.script strict) k .variable = some next ∧
    t = h.setNode 36 next.target ∧ t.node 36 = some next.target ∧
    next.read (.script strict) k = some .undef ∧ next.target.own k = some (varProperty .undef)

def Placed (strict : Bool) (h : World) (k : Key) (v : Objects.Value) (t : World) :=
  ∃ o next, h.node 36 = some o ∧ o.own k = some (varProperty .undef) ∧
    (env o).assign (.script strict) k v = some next ∧
    Set getter h 36 k v (.object 36) 1 (.normal true,t) ∧
    t.node 36 = some next.target ∧ next.read (.script strict) k = some v ∧
    Get getter t 36 k (.object 36) 1 (.normal v,t)

theorem introduced (ok : introduce h k = some t) (strict : Bool) : Introduced strict h k t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  cases absent : o.own k with
  | some => rw [absent] at rest;cases rest
  | none =>
    cases ext : o.extensible <;> rw [absent,ext] at rest <;> cases rest
    exact ⟨o,globalWrite (env o) k .undef,node,absent,ext,
      declare_script rfl absent ext strict,rfl,Heap.node_setNode node _,
      read_script rfl strict _,Object.own_put ..⟩

theorem placed (ok : place h k v = some t) (strict : Bool) : Placed strict h k v t := by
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

end JsProof.Test262.StringGlobal

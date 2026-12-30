import Test262StringPatternMatch
import ObjectGlobalBindingRules

/-! Specialize the Script declaration and initializer steps of
StringGlobal to the RegExp realm's global identity. These declarations
become own data properties of the very object passed as bound this. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open TopLevel

def env (o : Object) : Env := {target := o}

def introduce (h : World) (k : Key) : Option World := do
  let o ← h.node globalId
  guard ((o.own k).isNone && o.extensible)
  return h.setNode globalId (o.put k (varProperty .undef))

def place (h : World) (k : Key) (v : Objects.Value) : Option World := do
  let o ← h.node globalId
  guard (o.own k = some (varProperty .undef))
  return h.setNode globalId (o.put k (varProperty v))

def Introduced (strict : Bool) (h : World) (k : Key) (t : World) :=
  ∃ o next, h.node globalId = some o ∧ o.own k = none ∧ o.extensible = true ∧
    (env o).declare (.script strict) k .variable = some next ∧
    t = h.setNode globalId next.target ∧ t.node globalId = some next.target ∧
    next.read (.script strict) k = some .undef ∧ next.target.own k = some (varProperty .undef)

def Placed (strict : Bool) (h : World) (k : Key) (v : Objects.Value) (t : World) :=
  ∃ o next, h.node globalId = some o ∧ o.own k = some (varProperty .undef) ∧
    (env o).assign (.script strict) k v = some next ∧
    Set getter h globalId k v (.object globalId) 1 (.normal true,t) ∧
    t.node globalId = some next.target ∧ next.read (.script strict) k = some v ∧
    Get getter t globalId k (.object globalId) 1 (.normal v,t)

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


def declareAll (h : World) : List String → Option World
  | [] => some h
  | n::ns => do declareAll (← introduce h (key n)) ns

inductive Declared (strict : Bool) : World → List String → World → Prop where
  | done : Declared strict h [] h
  | more : Introduced strict h (key n) t → Declared strict t ns u → Declared strict h (n::ns) u

theorem declared (ok : declareAll h ns = some u) (strict : Bool) : Declared strict h ns u := by
  induction ns generalizing h with
  | nil => cases ok; exact .done
  | cons n ns ih =>
    obtain ⟨t,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (introduced one strict) (ih rest)

end JsProof.Test262.StringBoundGlobal

import Test262IteratorShapeRealm
import ObjectClassHeritage

/-!
ECMA-262 (2025) §27.1.3.1.1. The intrinsic is a constructor that
rejects both an ordinary call and itself as NewTarget. The class
heritage operation reads the parent prototype, so a later superclass
construction can allocate using the derived constructor's prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorStream (Env)

def heritage : ClassDefinition.Heritage Cell :=
  ⟨functionProto,fun i => i == iterCtor,
    fun h i => get (IteratorStream.call ordinary) h i (key "prototype") (.object i) h.nodes.length⟩

def makeClass (h : Memory) (parent : ClassDefinition.Parent) : ObjectId × Memory :=
  let id := h.nodes.length
  let (_,t) := h.allocate (IteratorPlan.ctorObject (id+1) (some parent.ctor))
  let (_,z) := t.allocate {prototype := parent.proto,properties :=
    [(key "constructor",hidden id)]}
  (id,z)

def derive (h : Memory) : Option (ObjectId × Memory) := do
  let (.normal parent,t) ← ClassDefinition.select heritage h (.object iterCtor) | none
  return makeClass t parent

def Derived (h : Memory) (i : ObjectId) (t : Memory) :=
  ∃ p u, ClassDefinition.Selected heritage h (.object iterCtor) (.normal p,u) ∧
    makeClass u p = (i,t)

theorem derived_iff {h i t} : derive h = some (i,t) ↔ Derived h i t := by
  constructor
  · intro ok
    obtain ⟨⟨exit,u⟩,selected,rest⟩ := unpack ok
    cases exit with
    | normal p => exact ⟨p,u,ClassDefinition.select_iff.mp selected,Option.some.inj rest⟩
    | _ => cases rest
  · rintro ⟨p,u,sel,made⟩
    exact repack (ClassDefinition.select_iff.mpr sel) (congrArg some made)

def construct (h : Memory) : Option ObjectId → Option Response
  | none => some (.typeError,h)
  | some target => do
    if target = iterCtor then return (.typeError,h)
    let p ← readPrototype h target
    let (i,t) := h.allocate {prototype := some p}
    return (.normal (.object i),t)

theorem active_function (h : Memory) :
    construct h none = some (.typeError,h) ∧
    construct h (some iterCtor) = some (.typeError,h) := ⟨rfl,rfl⟩

theorem fresh {h nt i t} (ok : construct h nt = some (.normal (.object i),t)) :
    ∃ target p, nt = some target ∧ target ≠ iterCtor ∧
      (∀ ops, Get ops h target (key "prototype") (.object target) h.nodes.length
        (.normal (.object p),h)) ∧ h.node i = none ∧ t.node i = some {prototype := some p} := by
  cases nt with
  | none => cases ok
  | some target =>
    rw [construct] at ok
    split at ok
    · cases ok
    next different =>
      obtain ⟨p,read,eq⟩ := unpack ok
      cases eq
      exact ⟨target,p,rfl,different,readPrototype_ok read,
        h.allocate_fresh {prototype := some p},h.node_allocate {prototype := some p}⟩

def instanceOf (h : Memory) (cls : ObjectId) (own expected : Bool) : Option Memory := do
  let (.normal (.object i),t) ← construct h (some cls) | none
  let answer ← hasInstance t (if own then cls else iterCtor) i
  guard (decide (answer = expected))
  return t

def InstanceOf (h : Memory) (cls : ObjectId) (own expected : Bool) (t : Memory) :=
  ∃ i, construct h (some cls) = some (.normal (.object i),t) ∧
    hasInstance t (if own then cls else iterCtor) i = some expected

theorem instance_iff {h cls own expected t} :
    instanceOf h cls own expected = some t ↔ InstanceOf h cls own expected t := by
  constructor
  · intro ok
    obtain ⟨⟨exit,z⟩,made,rest⟩ := unpack ok
    cases exit with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨answer,test,rest⟩ := unpack rest
        obtain ⟨_,hit,eq⟩ := unpack rest
        cases eq
        have same : answer = expected := of_decide_eq_true (guarded hit)
        exact ⟨i,made,same ▸ test⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨i,made,test⟩
    have ok : (guard (decide (expected = expected)) : Option Unit) = some () := by
      rw [decide_eq_true (rfl : expected = expected)];rfl
    exact repack made (repack test (repack ok rfl))
end JsProof.Test262.IteratorShape

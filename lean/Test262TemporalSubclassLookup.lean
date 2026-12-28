import Test262TemporalSubclassSetup

/-!
The constructor property on a test instance can be an accessor.
Ordinary method lookup has to step past it to reach the intrinsic.
The indirect call on a subclass constructor inherits from its base.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)
open TemporalBuiltin (ValueSlot)

variable {S : Type} {h : Heap S} {r : Realm} {p : Request} {c : Trial}
  {u z : World S} {d : Descriptor} {v : Payload} {i : ObjectId}

def Separate (p : Request) :=
  key "prototype" ≠ key p.method ∧ key p.method ≠ key "constructor"

def MethodRead (z : World S) (p : Request) (i fn : ObjectId) : Prop :=
  ∀ ops, Get ops z.heap i (key p.method) (.object i) 3 (.normal (.object fn),z.heap)

theorem methodRead (a : Prepared u r c d v i z) (live : Live r p z)
    (distinct : Separate p) (instanceCall : p.init.isSome = true) : MethodRead z p i r.method := by
  intro ops
  have entry := live.methodSlot
  rw [instanceCall] at entry
  obtain ⟨base,node,own⟩ := entry
  have recv := a.receiver
  have parent := a.parent
  have absent (j : ObjectId) : (decoration j d).own (key p.method) = none := by
    rw [decoration,Object.own_put_other _ distinct.2]
    rfl
  refine ⟨some ⟨r.parent,.data (.object r.method) true false true⟩,?_,?_⟩
  · rw [Trial.self] at recv
    split at recv
    · next derived =>
      rw [Trial.parent,ite_eq_left derived] at parent
      exact .parent recv rfl rfl (.parent parent (absent _) rfl (.own node own))
    · exact .parent recv (absent _) rfl (.own node own)
  · exact .data

theorem constructorRead (a : Prepared u r c d v i z) (ops : Calls S) {out}
    (read : Read ops z.heap (.object i) (some d) out) :
    Get ops z.heap i (key "constructor") (.object i) 2 out := by
  have recv := a.receiver
  have parent := a.parent
  rw [Trial.self] at recv
  split at recv
  · next derived =>
    rw [Trial.parent,ite_eq_left derived] at parent
    exact ⟨some ⟨u.heap.nodes.length,d⟩,.parent recv rfl rfl (.own parent (Object.own_put ..)),read⟩
  · exact ⟨some ⟨i,d⟩,.own recv (Object.own_put ..),read⟩

theorem staticRead (live : Live r p u) (s : p.init = none)
    (fn : u.heap.node i = some (objectFn r .staticSubclass)) :
    MethodRead u p i r.method := by
  have slot := live.methodSlot
  rw [s] at slot
  obtain ⟨o,node,own⟩ := slot
  intro ops
  exact ⟨_,.parent fn rfl rfl (.own node own),.data⟩

theorem constructorPoison {k : Names} (a : Prepared u r .poison (k.desc .poison) v i z)
    (ops : Calls S) :
    Get ops z.heap i (key "constructor") (.object i) 2 (ops k.fn (.object i) [] z.heap) :=
  constructorRead a ops .getter

theorem speciesPoison (w : World S) (r : Realm) (ops : Calls S) :
    let a := names w
    let b := scaffold w r .poisonSpecies
    Get ops b.heap a.box (.symbol a.sym) (.object a.box) 1 (ops a.fn (.object a.box) [] b.heap) :=
  by
    let a := names w
    have data : (Trial.poisonSpecies.species a.id a.fn a.sym).own (.symbol a.sym) =
        some (.accessor (some a.fn) none true true) := by
      change (if Key.symbol a.sym = Key.symbol a.sym then some _ else none) = _
      exact ite_eq_left rfl
    exact ⟨_,.own (scaffolded w r .poisonSpecies).2.2.2 data,.getter⟩

end JsProof.Test262.TemporalSubclass

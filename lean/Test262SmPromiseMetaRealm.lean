import Test262PromiseSurfaceAccess
import Test262IntrinsicOwnMaterialize
import ObjectEnumerateOrdinary
import Test262HarnessSelfAtom

/-!
Complete the shared PromiseSurface data for the 16th-edition static methods. Object.keys snapshots all own keys and creates a fresh empty array in the same heap for each invocation. No getter is consulted in the enumeration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseMeta
open Objects
open GeneratorMeta (V flag key num str hidden fn functionProto objectProto link)
open PromiseSurface (ctor proto getter access speciesDescriptor speciesKey prototypeObject)

def constructorObject := fn functionProto "Promise" 1
  [hidden "all" (.object 19) true,
   hidden "allSettled" (.object 20) true,
   hidden "any" (.object 21) true,
   link proto false,
   hidden "race" (.object 22) true,
   hidden "reject" (.object 23) true,
   hidden "resolve" (.object 24) true,
   hidden "try" (.object 25) true,
   hidden "withResolvers" (.object PromiseSurface.factory) true,
   (speciesKey,speciesDescriptor)]

def world : GeneratorMeta.World :=
  let w := PromiseSurface.initial .plain
  let (_,w) := w.fresh .builtIn (fn functionProto "all" 1)
  let (_,w) := w.fresh .builtIn (fn functionProto "allSettled" 1)
  let (_,w) := w.fresh .builtIn (fn functionProto "any" 1)
  let (_,w) := w.fresh .builtIn (fn functionProto "race" 1)
  let (_,w) := w.fresh .builtIn (fn functionProto "reject" 1)
  let (_,w) := w.fresh .builtIn (fn functionProto "resolve" 1)
  let (_,w) := w.fresh .builtIn (fn functionProto "try" 1)
  let (_,w) := w.fresh .plain {prototype := some objectProto}
  {w with heap := w.heap.setNode ctor constructorObject}

def arrayPrototype : ObjectId := 26

theorem anchors :
    world.heap.node ctor = some constructorObject ∧
    world.heap.node proto = some prototypeObject ∧
    world.heap.node arrayPrototype = some {prototype := some objectProto} ∧
    world.data ctor (key "prototype") = some (.object proto) ∧
    constructorObject.own speciesKey = some speciesDescriptor ∧
    (world.role getter).callable = true ∧
    world.typeof (.object getter) = "function" :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem no_enumerable :
    constructorObject.ownKeys.filterMap (Enumerate.visible constructorObject) = [] ∧
    prototypeObject.ownKeys.filterMap (Enumerate.visible prototypeObject) = [] := ⟨rfl,rfl⟩

theorem species (receiver : V) :
    Get access world.heap ctor speciesKey receiver 1 (.normal receiver,world.heap) :=
  ⟨_,.own anchors.1 anchors.2.2.2.2.1,.getter⟩

def arrays : Arrays.Factory Unit := ⟨some arrayPrototype,fun _ _ => ()⟩

def enumeration := Enumerate.ordinary arrays access Assign.noBox

structure EmptyKeys (h : Heap Unit) (i j : ObjectId) (t : Heap Unit) : Prop where
  trace : ∃ r, Enumerate.Enumerates enumeration h (.enumerable .keys) (.object i) r ∧
    r.result = .normal j ∧ r.heap = t ∧ Enumerate.ResultArray enumeration r j
  fresh : Enumerate.Created arrays h [] j t
  length : ∃ o, t.node j = some o ∧ Arrays.lengthOf o = some (0,true)

theorem empty_keys {h : Heap Unit} {i o} (node : h.node i = some o)
    (hidden : o.ownKeys.filterMap (Enumerate.visible o) = []) :
    ∃ j t, EmptyKeys h i j t := by
  obtain ⟨j,t,allocated⟩ := Enumerate.create_small arrays h (vs := []) (Nat.zero_le _)
  let trace := Enumerate.Trace.mk (.normal j) t
    ((.effect (.keys i (.normal o.ownKeys))::Enumerate.queries o i o.ownKeys) ++ [.array [] j])
  have done : Enumerate.run enumeration h (.enumerable .keys) (.object i) = some trace := by
    rw [enumeration,Enumerate.keys node,hidden,Enumerate.observed,allocated]
    rfl
  have walked := Enumerate.run_iff.mp done
  have made := Enumerate.created allocated
  obtain ⟨obj,fresh,_,length,_⟩ := made.length
  exact ⟨j,t,⟨trace,walked,rfl,rfl,walked.array rfl⟩,made,⟨obj,fresh,length⟩⟩

theorem both_lists :
    ∃ j t k u, EmptyKeys world.heap ctor j t ∧
      Get access t ctor (key "prototype") (.object ctor) 1 (.normal (.object proto),t) ∧
      EmptyKeys t proto k u ∧ j ≠ k := by
  obtain ⟨j,t,first⟩ := empty_keys anchors.1 no_enumerable.1
  have target := first.fresh.preserves anchors.2.1
  obtain ⟨k,u,second⟩ := empty_keys target no_enumerable.2
  have read : Get access t ctor (key "prototype") (.object ctor) 1 (.normal (.object proto),t) :=
    ⟨_,.own (first.fresh.preserves anchors.1) (show constructorObject.own (key "prototype") =
      some (.data (.object proto) false false false) from rfl),.data⟩
  refine ⟨j,t,k,u,first,read,second,?_⟩
  obtain ⟨o,present,_⟩ := first.length
  intro eq
  rw [eq,second.fresh.fresh] at present;cases present

end JsProof.Test262.SmPromiseMeta

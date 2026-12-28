import Test262TemporalSubclassResult
import Test262TemporalBrandRealm

/-!
The intrinsic constructor, its prototype and the invoked method are
obtained by ordinary reads. A closed witness is built for each name,
so the universal live-realm theorem cannot pass vacuously.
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
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)

structure Realm where
  root : ObjectId
  ctor : ObjectId
  parent : ObjectId
  method : ObjectId

def Request.target (p : Request) :=
  TemporalBuiltin.Target.method p.family.name p.init.isSome p.method

structure Live (r : Realm) (p : Request) {S : Type} (w : World S) : Prop where
  constructorSlot : ValueSlot w.heap r.root p.family.name r.ctor
  parentSlot : PrototypeSlot w.heap r.ctor r.parent
  methodSlot : ValueSlot w.heap (if p.init.isSome then r.parent else r.ctor) p.method r.method
  present : ∃ o, w.heap.node r.parent = some o
  callable : IntrinsicIntegrity.Open w.heap r.method

variable {r : Realm} {q : Request} {S : Type} {w t : World S}

theorem Live.read (live : Live r q w) (s : Bool) :
    Resolved s w.heap r.root r.parent (.instanceProto q.family.name) ∧
    Resolved s w.heap r.root r.method q.target := by
  refine ⟨TemporalBuiltin.resolved s (.instanceProto live.constructorSlot live.parentSlot),?_⟩
  have method := live.methodSlot
  unfold Request.target
  cases h : q.init.isSome with
  | true =>
    rw [h] at method
    exact TemporalBuiltin.resolved s (.member live.constructorSlot live.parentSlot method)
  | false =>
    rw [h] at method
    exact TemporalBuiltin.resolved s (.method live.constructorSlot method)

theorem Live.preserved (live : Live r q w) (ext : w.extendsHeap t) : Live r q t := by
  obtain ⟨o,h⟩ := live.present
  obtain ⟨m,b,op⟩ := live.callable
  exact ⟨TemporalBrand.keeps ext live.constructorSlot,TemporalBrand.keeps ext live.parentSlot,
    TemporalBrand.keeps ext live.methodSlot,⟨o,(ext.2 _ _ h).1⟩,⟨m,(ext.2 _ _ b).1,op⟩⟩

namespace Fixture
def realm : Realm := ⟨0,1,2,3⟩

def root (p : Request) := ({} : Object).put (key p.family.name) (.data (.object 1) true false true)
def base := ({} : Object).put (key "prototype") (.data (.object 2) false false false)
def withMethod (p : Request) (o : Object) :=
  o.put (key p.method) (.data (.object 3) true false true)

def world (p : Request) : World Unit :=
  let ctor := if p.init.isSome then base else withMethod p base
  let parent := if p.init.isSome then withMethod p {} else {}
  ⟨⟨[root p,ctor,parent,{}],()⟩,fun _ => none,0⟩

theorem live (p : Request) (distinct : key "prototype" ≠ key p.method) :
    Live realm p (world p) := by
  unfold world
  dsimp only
  cases h : p.init.isSome with
  | true =>
    refine ⟨⟨root p,rfl,Object.own_put ..⟩,⟨base,rfl,Object.own_put ..⟩,?_,⟨_,rfl⟩,⟨_,rfl,rfl⟩⟩
    rw [h]
    exact ⟨withMethod p {},rfl,Object.own_put ..⟩
  | false =>
    refine ⟨⟨root p,rfl,Object.own_put ..⟩,⟨withMethod p base,rfl,?_⟩,?_,⟨_,rfl⟩,⟨_,rfl,rfl⟩⟩
    · unfold withMethod
      rw [Object.own_put_other _ distinct]
      exact Object.own_put ..
    · rw [h]
      exact ⟨withMethod p base,rfl,Object.own_put ..⟩
end Fixture

end JsProof.Test262.TemporalSubclass

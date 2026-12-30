import ObjectTemporalTargetReflect
import Test262TemporalHelpers
import Test262TemporalBrandRealm

/-!
The source constructor is resolved in a live realm and carries its
own prototype and constructor link. Test262Error uses its own prototype.
All of these references persist through the modeled allocations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTarget
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Target
open GeneratorMeta (key ascii V)
open TemporalHelpers (Matches Helper)
open TemporalBuiltin (ValueSlot PrototypeSlot)

structure Realm where
  root : ObjectId
  ctor : ObjectId
  prototype : ObjectId
  functionProto : ObjectId
  arrayProto : ObjectId
  errorProto : ObjectId
  errorCtor : ObjectId

structure Live (r : Realm) (f : Family) (w : World S) : Prop where
  entry : ValueSlot w.heap r.root f.name r.ctor
  slot : PrototypeSlot w.heap r.ctor r.prototype
  back : ValueSlot w.heap r.prototype "constructor" r.ctor
  error : ValueSlot w.heap r.errorProto "constructor" r.errorCtor

variable {S : Type} {w t : World S} {r : Realm} {f : Family}

theorem Live.kept (live : Live r f w) (e : w.extendsHeap t) : Live r f t :=
  ⟨TemporalBrand.keeps e live.entry,TemporalBrand.keeps e live.slot,
    TemporalBrand.keeps e live.back,TemporalBrand.keeps e live.error⟩

theorem Live.resolved (live : Live r f w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor f.name) :=
  TemporalBuiltin.resolved strict (.ctor live.entry)

def exampleRealm : Realm := ⟨0,1,2,3,4,5,6⟩

def links (id : ObjectId) : Object :=
  ({} : Object).put (key "constructor") (.data (.object id) true false true)

def exampleWorld (f : Family) : World Unit :=
  ⟨⟨[({} : Object).put (key f.name) (.data (.object 1) true false true),
    classObject 3 2,links 1,{},{},links 6,{}],()⟩,fun _ => none,0⟩

theorem available (f : Family) : Live exampleRealm f (exampleWorld f) :=
  ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨classObject 3 2,rfl,Object.own_put _ _ _⟩,
    ⟨links 1,rfl,Object.own_put _ _ _⟩,⟨links 6,rfl,Object.own_put _ _ _⟩⟩

def DerivedCase (r : Realm) (w : World S) (v : Payload) (t : World S) :=
  ∃ c p i u, Derived w r.ctor r.prototype r.functionProto v c p i u t

theorem subclass (live : Live r f w) {v : Payload} (valid : v.valid = true) :
    ∃ t, DerivedCase r w v t ∧ w.extendsHeap t := by
  obtain ⟨_,node,_⟩ := live.back
  obtain ⟨c,p,i,u,t,run⟩ := derived r.functionProto (w := w) (base := r.ctor) live.slot node valid
  exact ⟨_,⟨c,p,i,u,run⟩,run.preserves⟩

end JsProof.Test262.TemporalTarget

import Test262TemporalValueOfSyntax

/-!
Resolve the Temporal namespace, constructor, from and valueOf. Ordinary
numeric conversion first searches for the well-known symbol through
the receiver, its family prototype and Object.prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalValueOf
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalInvalid (Realm Ready)
open TemporalLex (Reader take word string endTest arrow)

structure Extra where
  error : TypeErrorInfo
  method : ObjectId
  primitiveSymbol : SymbolId

variable {S : Type} {r : Realm} {e : Extra} {f : Family} {w t u : World S}
  {ns ks : Names} {env env' : Env} {i : ObjectId} {p : Program} {strict : Bool}

structure Live (r : Realm) (e : Extra) (f : Family) (w : World S) : Prop where
  global : TemporalTypes.Global r e.error (site f) w
  ctor : r.calls r.ctor = true
  valueSlot : TemporalBuiltin.ValueSlot w.heap (r.prototype f) "valueOf" e.method
  callable : r.calls e.method = true
  primitive : ∃ a b, w.heap.node (r.prototype f) = some a ∧ a.prototype = some r.objectProto ∧
    a.own (.symbol e.primitiveSymbol) = none ∧ w.heap.node r.objectProto = some b ∧
    b.own (.symbol e.primitiveSymbol) = none ∧ b.prototype = none

theorem Live.keep (h : Live r e f w) (ext : w.extendsHeap t) :
    Live r e f t := by
  obtain ⟨a,b,proto,parent,localKey,root,base,stop⟩ := h.primitive
  refine ⟨h.global.preserved ext,h.ctor,TemporalBrand.keeps ext h.valueSlot,h.callable,?_⟩
  exact ⟨a,b,(ext.2 _ _ proto).1,parent,localKey,(ext.2 _ _ root).1,base,stop⟩

namespace Example
open TemporalInvalid.Example (box)
def realm : Realm := ⟨⟨0,1,2,3,fun _ => 4,5,fun i => [3,5,7,9,10].contains i⟩,6,7⟩
def info : Extra := ⟨⟨8,9⟩,10,0⟩
def world (f : Family) : World Unit :=
  ⟨⟨[box f.name 3,{}, {},TemporalInvalid.Example.ctor (site f),box "valueOf" 10,{},
      box "constructor" 7,{},box "constructor" 9,{},{}],()⟩,fun _ => none,1⟩

theorem live (f : Family) : Live realm info f (world f) := by
  refine ⟨⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl,⟨_,rfl,rfl⟩⟩,
    ⟨_,rfl,rfl⟩,by decide⟩,rfl,⟨_,rfl,rfl⟩,rfl,⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
end Example

end JsProof.Test262.TemporalValueOf

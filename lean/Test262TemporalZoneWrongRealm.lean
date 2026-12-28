import Test262TemporalZoneWrongInput

/-!
Keep Now, Duration, the two native error constructors and both array
literals in the same realm. The lifetime of each lookup includes all
subsequent table and error allocations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneWrong
open Objects Objects.Temporal
open Values (Text Datum)
open GeneratorMeta (V ascii)
open TemporalCalendar (Row Cell Make Sample Wrong)
open TemporalZone (Realm Aux)
open TemporalTypes (TypeErrorInfo Fault errors)

open TemporalBuiltin (ValueSlot PrototypeSlot)

structure Live (r : Realm) (e : Aux) (te : TypeErrorInfo) (k : Now.Kind)
    {S : Type} (w : World S) : Prop where
  main : TemporalZone.Live r e k w
  typeError : ValueSlot w.heap te.proto "constructor" te.ctor
  apart : te.ctor ≠ e.rangeCtor
  duration : ValueSlot w.heap r.root "Duration" e.ctor
  proto : PrototypeSlot w.heap e.ctor (e.prototype .duration)
  parent : ∃ o, w.heap.node (e.prototype .duration) = some o

variable {S : Type} {w u : World S} {k : Now.Kind} {te : TypeErrorInfo} {r : Realm} {e : Aux}

theorem Live.later (h : Live r e te k w) (ext : w.extendsHeap u) : Live r e te k u := by
  obtain ⟨_,base⟩ := h.parent
  exact ⟨h.main.later ext,TemporalBrand.keeps ext h.typeError,h.apart,
    TemporalBrand.keeps ext h.duration,TemporalBrand.keeps ext h.proto,_,(ext.2 _ _ base).1⟩

theorem Live.select (h : Live r e te k w) (f : Fault) :
    TemporalZone.Live r (errors e te f) k w := by
  cases f with
  | range => exact h.main
  | type => exact ⟨h.main.now,h.typeError,h.main.array⟩

namespace Fixture
open TemporalNow.Fixture (prop parent realm)
open GeneratorMeta (key)
def aux : Aux :=
  ⟨⟨0,10,11,14,fun _ => 15,2,fun i => [2,3,4,6,7,9,13,14].contains i⟩,8,9⟩

def info : TypeErrorInfo := ⟨12,13⟩

def world (k : Now.Kind) : World Unit :=
  ⟨⟨[{properties := [prop "Now" 1,prop k.family.name 4,prop "Duration" 14]},
      {properties := [prop k.name 2,prop "timeZoneId" 3]},{},{},
      {properties := [(key "prototype",.data (.object 5) false false false)]},parent k,{},{},
      {properties := [prop "constructor" 9]},{},{},{},
      {properties := [prop "constructor" 13]},{},
      {properties := [(key "prototype",.data (.object 15) false false false)]},{}],()⟩,
    fun _ => none,0⟩

theorem live (k : Now.Kind) : Live realm aux info k (world k) := by
  cases k <;> refine ⟨⟨⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,
    ⟨_,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,?_⟩,⟨_,rfl,rfl⟩,⟨_,rfl⟩⟩,
    ⟨_,rfl,rfl⟩,by decide,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl⟩⟩
  all_goals
    intro a yes
    cases a <;> first | exact ⟨_,rfl,rfl⟩ | cases yes
end Fixture

end JsProof.Test262.TemporalZoneWrong

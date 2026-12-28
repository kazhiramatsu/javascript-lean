import Test262TemporalZoneSyntax

/-!
Resolve the Now intrinsic and validate the RangeError prototype in
the same heap. An exception allocates exactly one object and the
harness reads its inherited constructor with that fresh receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZone
open Objects Objects.Temporal
open Objects.Temporal.ZoneString (Zone Verdict label stamp Clock)
open GeneratorMeta (V str flag key)
open Values (Text)
open TemporalInvalid (text)

abbrev Realm := TemporalNow.Realm
abbrev Aux := TemporalInvalid.Realm

structure Live (r : Realm) (e : Aux) (k : Now.Kind) {S : Type} (w : World S) : Prop where
  now : TemporalNow.Live r k w
  range : TemporalBuiltin.ValueSlot w.heap e.rangeProto "constructor" e.rangeCtor
  array : ∃ obj, w.heap.node e.arrayProto = some obj

variable {S : Type} {w t : World S} {r : Realm} {e : Aux} {k : Now.Kind}

theorem Live.later (h : Live r e k w) (ext : w.extendsHeap t) : Live r e k t := by
  obtain ⟨o,node⟩ := h.array
  exact ⟨h.now.preserved ext,TemporalBrand.keeps ext h.range,⟨_,(ext.2 _ _ node).1⟩⟩

theorem exception (h : Live r e k w) :
    ∃ t, TemporalInvalid.Caught e w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,empty,pres⟩ := World.push_state w (TemporalInvalid.rangeObject e) none
  obtain ⟨o,base,own⟩ := (h.later pres).range
  refine ⟨_,⟨_,rfl,fresh,node,empty,?_⟩,pres⟩
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

namespace Fixture
def extra : Aux :=
  ⟨⟨0,10,11,4,fun _ => 5,2,fun i => [2,3,4,6,7,9].contains i⟩,8,9⟩

def init (k : Now.Kind) : World Unit :=
  let w := TemporalNow.Fixture.world k
  let t := w.push (TemporalBuiltin.Example.box "constructor" 9) none
  ((t.push {} none).push {} none).push {} none

theorem live (k : Now.Kind) : Live TemporalNow.Fixture.realm extra k (init k) := by
  refine ⟨(TemporalNow.Fixture.live k).preserved ?_,⟨_,rfl,rfl⟩,⟨_,rfl⟩⟩
  unfold init
  exact World.append (World.push_preserves _ _ _)
    (World.append (World.push_preserves _ _ _)
      (World.append (World.push_preserves _ _ _) (World.push_preserves _ _ _)))

end Fixture

end JsProof.Test262.TemporalZone

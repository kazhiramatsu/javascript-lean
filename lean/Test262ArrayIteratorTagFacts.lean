import Test262ArrayIteratorStart
import ObjectTag

/-! The prototype and the array generator instance expose the same tag
through own and inherited reads, with distinct receiver identities.
Object.prototype.toString first classifies the original generator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIteratorTag
open Objects
open StringScripts (getter State)
open ArrayIterator (Context Created created tag)
open PrimitiveHome (key)

def c := Context.bare
def heap := c.heap
def owner := c.owner
def instanceId := c.iterator.1
def value := Objects.Value.primitive (.text tag)

def operations : Tagging.Operations State where
  realm := StringCreation.boxes
  brands := ⟨fun _ i => decide (i = 1 ∨ i = c.array.1),fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get getter h i k v 3

theorem key_read :
    Get getter heap c.kind.globalId (key "Symbol") (.object c.kind.globalId) 3
      (.normal (.object c.kind.symbolId),heap) ∧
    Get getter heap c.kind.symbolId (key "toStringTag") (.object c.kind.symbolId) 3
      (.normal (.symbol Symbols.Constant.toStringTag.id),heap) ∧
    Tagging.tagKey = IteratorObjects.tagKey :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

theorem direct :
    Lineage.objectGet StringCreation.boxes heap (.object instanceId) =
      some (.normal (.object owner),heap) ∧
    Get getter heap owner Tagging.tagKey (.object owner) 1 (.normal value,heap) :=
  ⟨(created c).parents.1,get_iff.mpr rfl⟩

theorem inherited :
    heap.node instanceId = some (StringScripts.proto owner) ∧
    Get getter heap instanceId Tagging.tagKey (.object instanceId) 3 (.normal value,heap) :=
  ⟨(created c).generator,get_iff.mpr rfl⟩

theorem borrowed :
    Get getter heap 0 Conversion.toStringKey (.object 0) 3 (.normal (.object 3),heap) ∧
    Get getter heap 3 (key "call") (.object 3) 3 (.normal (.object c.kind.callId),heap) ∧
    Arrays.classify operations.brands heap (.object instanceId) heap.nodes.length =
      some (.normal false) ∧
    Tagging.Describes operations heap (.object instanceId) (.normal (Tagging.surround tag),heap) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,Tagging.sound rfl⟩

end JsProof.Test262.ArrayIteratorTag

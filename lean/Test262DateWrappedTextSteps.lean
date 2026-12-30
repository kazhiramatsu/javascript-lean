import Test262DateWrappedTextSetup

/-! Unbox the String with the default primitive hint. Date parses
that text using the Date Time String Format. Allocation is after the
conversion. The final valueOf dispatch is on a different prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateWrappedText
open Objects Dates
open Values (Text)
open BoxedBrand (State Receiver freshId)
open GeneratorMeta (key V)

def date : Object := {prototype:=some 5}
def result (s : Text) (e : Epoch) := (initial s).push date (some e)
def index (s : Text) := (initial s).heap.nodes.length

structure Converted (s : Text) (e : Epoch) : Prop where
  wrapperRead : Selected s
  parsed : Canonical.Parsed s e
  clipping : TimeClip.Clips (Canonical.number e) e
  argument : Argument.Steps ops 0 (initial s) wrapper (.normal e,(initial s).heap)
  ctor : BoxedBrand.Reads (initial s).heap 1 "Date" 20
  prototype : BoxedBrand.Reads (initial s).heap 20 "prototype" 5
  distinct : freshId ≠ index s
  node : (result s e).heap.node (index s) = some date
  slot : (result s e).internal (index s) = some e
  inherited : BoxedBrand.Reads (result s e).heap (index s) "valueOf" 15 2
  value : DateValueSlot.invoke (result s e) (index s) =
    some (e.value,result s e)
  kept : (initial s).extendsHeap (result s e)

theorem converted {s e} (valid : (Receiver.string s).valid = true)
    (read : Canonical.parse s = some e) : Converted s e := by
  have box := selected valid
  have parsed := Canonical.parsed read
  have outer : Argument.Steps ops 0 (initial s) wrapper (.normal e,(initial s).heap) :=
    .other box.absent (.value box.select ⟨e,parsed,parsed.clipped,rfl⟩)
  have proto := BoxedBrand.keeps (.string s) .posZero
    (show BoxedBrand.initial.node 5 = some (BoxedBrand.parent (some 0) 14) from rfl)
  obtain ⟨absent,node,slot,ext⟩ := (initial s).pushed date (some e)
  have inherits : BoxedBrand.Reads (result s e).heap (index s) "valueOf" 15 2 :=
    fun _ => ⟨_,Search.parent node rfl rfl
      (Search.own (d:=BoxedBrand.link 15) (ext.2 _ _ proto).1 rfl),.data⟩
  refine ⟨box,parsed,parsed.clipped,outer,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,
    ?_,node,slot,inherits,?_,ext⟩
  · intro eq
    change (initial s).heap.node (index s) = none at absent
    rw [← eq] at absent
    cases absent.symm.trans box.created.lookup
  · rw [DateValueSlot.invoke,result,index,slot]
    rfl

end JsProof.Test262.DateWrappedText

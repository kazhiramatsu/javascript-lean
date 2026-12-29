import Test262DateDisplayRealm
import Test262DateValueSlot
import ObjectDateCanonical
import ObjectDateISO

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateDisplayRealm
open Objects Objects.Dates
open GeneratorMeta (key)
open Values (Text)

variable {w : World Unit} {i : ObjectId} {e : Epoch} {s : Text}

structure StaticParse (w : World Unit) (s : Text) (e : Epoch) : Prop where
  reads : IntrinsicOwn.Reads w.heap 0 (key "parse") (.object 23)
  callable : realm.calls 23 = true
  numeric : Canonical.Parsed s e
  result : e.value = .primitive (.number (Canonical.number e))

theorem Ready.parsed (pre : Ready w) (input : Canonical.Parsed s e) : StaticParse w s e :=
  ⟨IntrinsicOwn.HasSlot.read pre.parse,rfl,input,by cases e <;> rfl⟩

theorem Ready.valueRead (pre : Ready w) (obj : DateRealm.Holds realm w i e) :
    DateValueSlot.ValueRead realm 18 w i e := by
  obtain ⟨_,node,part⟩ := pre.value
  refine ⟨obj,rfl,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node part),.data⟩,?_⟩
  rw [DateValueSlot.invoke,obj.slot];rfl

structure ISORead (w : World Unit) (i : ObjectId) (s : Text) : Prop where
  callable : realm.calls 17 = true
  lookup : ∀ call, Get call w.heap i ToJSON.isoKey (.object i) 2 (.normal (.object 17),w.heap)
  execution : ISO.Steps w (.object i) (.normal s)

theorem Ready.isoRead (pre : Ready w) (obj : DateRealm.Holds realm w i e)
    (iso : ISO.render e = some (.normal s)) : ISORead w i s := by
  obtain ⟨_,node,part⟩ := pre.iso
  exact ⟨rfl,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node part),.data⟩,
    ISO.sound ((ISO.present obj.slot).trans iso)⟩

end JsProof.Test262.DateDisplayRealm

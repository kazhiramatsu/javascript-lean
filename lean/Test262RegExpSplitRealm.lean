import Test262RegExpParts

/-! A fresh, shared realm for borrowed symbolic split calls.
Object.prototype.constructor leads to the Object intrinsic. A
missing @@species on Object selects the default constructor. Plain
function expressions used as holders have a distinct prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitRealm
open Objects
open StringScripts (World proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpMatchReject (speciesKey)
open SpeciesConstructor (ctorKey)

def defineId := RegExpItems.initial.nodes.length

def initial : World :=
  let h := RegExpItems.initial
  let base := ((h.node 0).getD {}).put ctorKey (BoxedBrand.link objId)
  let c := ((h.node objId).getD {}).put (key "defineProperty") (BoxedBrand.link defineId)
  let u := (h.setNode 0 base).setNode objId c
  (u.allocate (proto functionPrototype)).2

def definers : List Lookup :=
  [⟨globalId,key "Object",.object objId⟩,⟨objId,key "defineProperty",.object defineId⟩]

def loan := RegExpProtocol.Kind.split.loan

theorem available : Resolved initial definers ∧ Resolved initial speciesKey ∧
    Resolved initial loan ∧ Resolved initial RegExpItems.brandPath :=
  ⟨resolved rfl,resolved rfl,resolved rfl,resolved rfl⟩

theorem inherited :
    Get StringScripts.getter initial 0 ctorKey (.object 0) 3 (.normal (.object objId),initial) ∧
    Get StringScripts.getter initial objId StringMatchIterator.species (.object objId) 3
      (.normal .undef,initial) := ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

def holder (h : World) : ObjectId × World :=
  let (fn,t) := h.allocate (proto functionPrototype)
  let (p,u) := t.allocate (proto 0 [(ctorKey,BoxedBrand.link fn)])
  let f := proto functionPrototype [(RegExpConstructor.protoKey,.data (.object p) true false false)]
  (fn,u.setNode fn f)

def plain (h : World) (i : ObjectId) :=
  h.allocate (proto 0 [(ctorKey,.fresh (.object i))])

def realm (h : World) : StringFlags.Realm := ⟨h,{}⟩

end JsProof.Test262.RegExpSplitRealm

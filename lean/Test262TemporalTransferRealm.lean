import Test262TemporalTransferSyntax

/-!
Source methods, destination prototypes, exception constructors and
accessors belong to one heap. The destination and receiver may share
both their constructor and their prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalInvalid (Realm)

structure Endpoints where
  ctor : ObjectId
  getter : ObjectId

def target (m : Method) : TemporalBuiltin.Target :=
  if m.constructor then .ctor m.owner.name else .method m.owner.name true m.name

def callable (r : Realm) (m : Method) := if m.constructor then r.ctor else r.fn

def Clean (r : Realm) (w : World S) :=
  ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧
    o.own (key "fractionalSecondDigits") = none ∧ o.own (key "roundingMode") = none ∧
    o.own (key "smallestUnit") = none

structure Live (r : Realm) (e : Endpoints) (m : Method) (w : World S) : Prop where
  first : ValueSlot w.heap r.root m.owner.name r.ctor
  second : PrototypeSlot w.heap r.ctor (r.prototype m.owner)
  member : m.constructor = false → ValueSlot w.heap (r.prototype m.owner) m.name r.fn
  callee : r.calls (callable r m) = true
  destination : ValueSlot w.heap r.root "ZonedDateTime" e.ctor
  resultProto : PrototypeSlot w.heap e.ctor (r.prototype .zonedDateTime)
  getter : IntrinsicOwn.HasSlot w.heap (r.prototype .zonedDateTime) (key "timeZoneId")
    (TemporalGetter.field e.getter)
  error : ValueSlot w.heap r.rangeProto "constructor" r.rangeCtor
  clean : Clean r w

variable {S : Type} {w t : World S} {r : Realm} {e : Endpoints} {m : Method}

theorem Live.preserved (pre : Live r e m w) (pres : w.extendsHeap t) : Live r e m t := by
  obtain ⟨o,node,other⟩ := pre.clean
  exact ⟨TemporalBrand.keeps pres pre.first,TemporalBrand.keeps pres pre.second,
    fun k => TemporalBrand.keeps pres (pre.member k),pre.callee,
    TemporalBrand.keeps pres pre.destination,TemporalBrand.keeps pres pre.resultProto,
    TemporalBrand.keeps pres pre.getter,TemporalBrand.keeps pres pre.error,
    o,(pres.2 _ _ node).1,other⟩

theorem Live.resolved (strict : Bool) (pre : Live r e m w) :
    (target m).Listed ∧ TemporalBuiltin.Resolved strict w.heap r.root (callable r m) (target m) := by
  refine ⟨TemporalBuiltin.listed (by cases m <;> rfl),TemporalBuiltin.resolved _ ?_⟩
  unfold target callable
  cases eq : m.constructor with
  | true => exact .ctor pre.first
  | false => exact .member pre.first pre.second (pre.member eq)

theorem exception (h : Live r e m w) :
    ∃ t, TemporalInvalid.Caught r w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,empty,pres⟩ := World.push_state w (TemporalInvalid.rangeObject r) none
  obtain ⟨o,base,own⟩ := (h.preserved pres).error
  refine ⟨_,⟨_,rfl,fresh,node,empty,?_⟩,pres⟩
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

namespace Fixture

def realm (m : Method) : Realm :=
  ⟨⟨0,1,2,if m.owner = .zonedDateTime then 8 else 3,
    fun f => if f = .zonedDateTime then 9 else 4,5,
    fun j => [3,5,7,8,10].contains j⟩,6,7⟩

def endpoints : Endpoints := ⟨8,10⟩

def world (m : Method) : World Unit :=
  let root := TemporalBuiltin.Example.box "ZonedDateTime" 8
  let root := if m.owner = .zonedDateTime then root
    else root.put (key m.owner.name) (.data (.object 3) true false true)
  let proto := TemporalBuiltin.Example.box m.name 5
  let zoned : Object := if m = .replace then proto else {}
  let zoned := zoned.put (key "timeZoneId") (TemporalGetter.field 10)
  ⟨⟨[root,{}, {},TemporalBuiltin.Example.owner 4,proto,{},
      TemporalBuiltin.Example.box "constructor" 7,{},TemporalBuiltin.Example.owner 9,zoned,{}],()⟩,
    fun _ => none,0⟩

theorem live (m : Method) : Live (realm m) endpoints m (world m) := by
  cases m <;> refine ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,?_,rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,
    ⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl,rfl,rfl,rfl⟩⟩
  all_goals intro h; first | cases h; done | exact ⟨_,rfl,rfl⟩

end Fixture

end JsProof.Test262.TemporalTransfer

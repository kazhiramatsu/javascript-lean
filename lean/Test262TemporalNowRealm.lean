import ObjectTemporalClockLaw
import Test262TemporalBrandRealm

/-!
A projection of a standard UTC realm. Check both property reads in the
callee expression and look up the constructor again in the output heap.
Record the ordinary prototype path separately from the internal brand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

inductive Field where
  | calendar | zone
  deriving Lean.ToExpr

def Field.name : Field → String
  | .calendar => "calendarId"
  | .zone => "timeZoneId"

def Field.enabled (a : Field) (k : Now.Kind) :=
  TemporalGetter.registered a.name (TemporalAPI.getters k.family.name)

structure Realm where
  root : ObjectId
  now : ObjectId
  method : ObjectId
  zone : ObjectId
  ctor : ObjectId
  proto : Family → ObjectId
  getter : Field → ObjectId

structure Live (r : Realm) (k : Now.Kind) {S : Type} (w : World S) : Prop where
  namespaceSlot : ValueSlot w.heap r.root "Now" r.now
  methodSlot : ValueSlot w.heap r.now k.name r.method
  zoneSlot : ValueSlot w.heap r.now "timeZoneId" r.zone
  ownerSlot : ValueSlot w.heap r.root k.family.name r.ctor
  parentSlot : PrototypeSlot w.heap r.ctor (r.proto k.family)
  present : ∃ o, w.heap.node (r.proto k.family) = some o
  enabled : IntrinsicIntegrity.Open w.heap r.method
  enabledZone : IntrinsicIntegrity.Open w.heap r.zone
  fields : ∀ a : Field, a.enabled k = true →
    IntrinsicOwn.HasSlot w.heap (r.proto k.family) (key a.name) (TemporalGetter.field (r.getter a))

variable {S : Type} {r : Realm} {k : Now.Kind} {w t : World S}

def path (name : String) := TemporalBuiltin.Target.method "Now" false name

theorem listed (k : Now.Kind) : (path k.name).Listed ∧ (path "timeZoneId").Listed := by
  constructor
  · exact TemporalBuiltin.listed (by cases k <;> decide)
  · exact TemporalBuiltin.listed (by decide)

theorem Live.read (h : Live r k w) (strict : Bool) :
    Resolved strict w.heap r.root r.method (path k.name) ∧
    Resolved strict w.heap r.root r.zone (path "timeZoneId") ∧
    Resolved strict w.heap r.root (r.proto k.family) (.instanceProto k.family.name) :=
  ⟨TemporalBuiltin.resolved strict (.method h.namespaceSlot h.methodSlot),
   TemporalBuiltin.resolved strict (.method h.namespaceSlot h.zoneSlot),
   TemporalBuiltin.resolved strict (.instanceProto h.ownerSlot h.parentSlot)⟩

theorem Live.preserved (h : Live r k w) (ext : w.extendsHeap t) : Live r k t := by
  obtain ⟨p,node⟩ := h.present
  obtain ⟨m,mh,mo⟩ := h.enabled
  obtain ⟨z,zh,zo⟩ := h.enabledZone
  exact ⟨TemporalBrand.keeps ext h.namespaceSlot,TemporalBrand.keeps ext h.methodSlot,
    TemporalBrand.keeps ext h.zoneSlot,TemporalBrand.keeps ext h.ownerSlot,
    TemporalBrand.keeps ext h.parentSlot,⟨p,(ext.2 _ _ node).1⟩,
    ⟨m,(ext.2 _ _ mh).1,mo⟩,⟨z,(ext.2 _ _ zh).1,zo⟩,
    fun a yes => TemporalBrand.keeps ext (h.fields a yes)⟩

namespace Fixture
def realm : Realm := ⟨0,1,2,3,4,fun _ => 5,fun a => match a with | .calendar => 6 | .zone => 7⟩

def parent (k : Now.Kind) : Object :=
  let o : Object := {}
  let o := if Field.calendar.enabled k then o.put (key "calendarId") (TemporalGetter.field 6) else o
  if Field.zone.enabled k then o.put (key "timeZoneId") (TemporalGetter.field 7) else o

def prop (s : String) (i : ObjectId) := (key s,Descriptor.data (.object i) true false true)

def world (k : Now.Kind) : World Unit :=
  ⟨⟨[{properties := [prop "Now" 1,prop k.family.name 4]},
      {properties := [prop k.name 2,prop "timeZoneId" 3]},{},{},
      {properties := [(key "prototype",.data (.object 5) false false false)]},parent k,{},{}],()⟩,
    fun _ => none,0⟩

theorem live (k : Now.Kind) : Live realm k (world k) := by
  cases k <;> refine ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,
    ⟨_,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,?_⟩
  all_goals
    intro a yes
    cases a <;> first | exact ⟨_,rfl,rfl⟩ | cases yes
end Fixture

end JsProof.Test262.TemporalNow

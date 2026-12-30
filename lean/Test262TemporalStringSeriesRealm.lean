import Test262TemporalStringSeriesResult

/-!
Witness a realm with the selected method, inherited epoch and zone
accessors, a RangeError prototype and clean options lookups.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
variable {S : Type} {w t u v : World S} {s : Signature} {z : Bool} {r : Realm}
  {p : Program} {a : Anchor} {q : Probe} {as : List Anchor} {x : Text} {b c : Point}
  {i j k : ObjectId} {strict : Bool}

open IntrinsicOwn (HasSlot)
open TemporalBrand (keeps)

structure Host where
  realm : Realm
  epoch : ObjectId
  zone : ObjectId
  fn : ObjectId

structure Home (h : Host) (s : Signature) (w : World S) : Prop where
  site : Live h.realm s.site w
  construct : h.realm.calls h.realm.ctor = true
  options : TemporalPrecision.Pristine h.realm h.fn w
  epoch : HasSlot w.heap (h.realm.prototype s.site.family) (key "epochNanoseconds")
    (TemporalGetter.field h.epoch)
  zone : s.zoned = true → HasSlot w.heap (h.realm.prototype s.site.family) (key "timeZoneId")
    (TemporalGetter.field h.zone)

variable {h : Host}

theorem Home.more (live : Home h s w) (ext : w.extendsHeap t) : Home h s t :=
  ⟨live.site.preserved ext,live.construct,live.options.more ext,keeps ext live.epoch,
    fun z => keeps ext (live.zone z)⟩

namespace Initial

open TemporalInvalid.Example (box ctor)

def host : Host :=
  ⟨{TemporalInvalid.Example.realm with calls := fun n =>
    n == 3 || n == 5 || n == 7 || n == 8 || n == 9},8,9,10⟩

def root (s : Signature) : Object :=
  let proto := if s.site.op.proto then box s.site.op.name 5 else {}
  let date := proto.put (key "epochNanoseconds") (TemporalGetter.field 8)
  if s.zoned then date.put (key "timeZoneId") (TemporalGetter.field 9) else date

def world (s : Signature) : World Unit :=
  ⟨⟨[box s.site.family.name 3,{}, {},ctor s.site,root s,{},box "constructor" 7,{}, {}, {},
    {prototype := some 1}],()⟩,fun _ => none,0⟩

theorem live (s : Signature) : Home host s (world s) := by
  refine ⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s.site,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,rfl,
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,
    ⟨root s,rfl,?_⟩,fun _ => ⟨root s,rfl,?_⟩⟩
  · unfold TemporalInvalid.Example.ctor
    cases f : s.site.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (TemporalInvalid.Example.distinct s.site.op)];rfl
  · unfold TemporalInvalid.holder
    cases f : s.site.op.proto with
    | false =>
      refine ⟨ctor s.site,rfl,?_⟩
      rw [TemporalInvalid.Example.ctor,f]
      exact Object.own_put _ _ _
    | true =>
      refine ⟨root s,rfl,?_⟩
      rcases s with ⟨_|_,_|_|_|_|_⟩ <;> first | rfl | cases f
  · rcases s with ⟨_|_,_|_|_|_|_⟩ <;> rfl
  · rename_i hz
    rcases s with ⟨_|_,_|_|_|_|_⟩ <;> first | rfl | cases hz

end Initial

end JsProof.Test262.TemporalStringSeries

import Test262TemporalZoneTypesZoned

/-!
Carry the uncoerced timeZone value through the nested record or the
formatting options. A failure only occurs after earlier option reads.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

open TemporalRelativeZone (action arguments Arguments options Before reads)
open TemporalRelativeReject (Entered entered)

def Relative (strict : Bool) (r : Realm) (fn : ObjectId) (m : Method) (id : ObjectId)
    (v : V) (w t : World S) :=
  ∃ i j u bag y outer z,
    Arguments strict r w m id i j u ∧
    Encoded r u (fields false) .timeZone v bag y ∧
    outer = y.heap.nodes.length ∧ z = y.push ((options m bag).object r fn) none ∧
    Entered r m i j outer z t ∧ Before t m outer bag ∧ ReadZone t bag false v

theorem relative {m : Method} (strict : Bool) (v : V) (h : Live r te fn (.relative m) w)
    (bound : Bound r (.relative m) i w) :
    ∃ t, Relative strict r fn m i v w t ∧ w.extendsHeap t := by
  obtain ⟨a,c,u,args,pair,wu⟩ := arguments strict h.relative bound.relative
  obtain ⟨bag,y,inner,stored,uy⟩ := encoded r u (fields false) .timeZone v
  obtain ⟨_,node,_,yz⟩ := World.push_state y ((options m bag).object r fn) none
  have uz := World.append uy yz
  obtain ⟨t,entry,zt⟩ := entered m y.heap.nodes.length (pair.more uz)
  have wt := World.append wu (World.append uz zt)
  have home := (h.keep wt).relative
  exact ⟨t,⟨_,_,_,_,_,_,_,args,inner,rfl,rfl,entry,(reads home (zt.2 _ _ node).1).1,
    readZone (stored.keep (World.append yz zt)) home.fields⟩,wt⟩

def format (v : V) : TemporalPrecision.Bag := .literal [(.timeZone,v)]

def Format (r : Realm) (fn i : ObjectId) (v : V) (w t : World S) :=
  let id := w.heap.nodes.length
  let seen := TemporalPrecision.Seen t id (format v)
  t = w.push ((format v).object r fn) none ∧ Brand .instantText i (.object id) t ∧
    seen .fractionalSecondDigits ∧ (format v).lookup .fractionalSecondDigits = .undef ∧
    seen .roundingMode ∧ (format v).lookup .roundingMode = .undef ∧
    seen .smallestUnit ∧ (format v).lookup .smallestUnit = .undef ∧
    seen .timeZone ∧ (format v).lookup .timeZone = v

theorem formatting (v : V) (h : Live r te fn .instantText w) (bound : Bound r .instantText i w) :
    ∃ t, Format r fn i v w t ∧ w.extendsHeap t := by
  obtain ⟨_,node,_,more⟩ := World.push_state w ((format v).object r fn) none
  have seen := TemporalPrecision.visible (h.keep more).pristine node
  exact ⟨_,⟨rfl,(bound.more more).brand _,seen _,rfl,seen _,rfl,seen _,rfl,seen _,rfl⟩,more⟩

end JsProof.Test262.TemporalZoneTypes

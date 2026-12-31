import Test262DateInstantEdgeRealm

/-! Fresh Temporal allocation and abrupt completion on the common heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096

abbrev Holds (s : Store) (i : ObjectId) (x : Payload) := Stored family s.time i x

variable {s t : Store} {x : Payload} {i : ObjectId}

theorem kept (h : Holds s i x) (ext : Extends s t) : Holds t i x := h.keep ext.2

structure Created (s : Store) (x : Payload) (i : ObjectId) (t : Store) : Prop where
  made : Make family s.time x i t.time
  fresh : s.time.heap.node i = none
  clear : t.dates.internal i = none
  preserves : Extends s t

theorem Created.holds (h : Created s x i t) : Holds t i x :=
  TemporalDurationString.stored h.made.created

theorem allocate (s : Store) (ok : x.valid = true) : ∃ i t, Created s x i t := by
  let o : Object := {prototype:=some (types x.family)}
  obtain ⟨j,z,h,_⟩ := TemporalDurationString.allocate family s.time ok
  have eq := h.result
  rw [World.create,ok,ite_eq_left rfl] at eq
  cases eq
  obtain ⟨fresh,_,clear,_⟩ := s.dates.pushed o none
  exact ⟨_,s.add o none (some x),h,fresh,clear,DateInstant.extended _ _ _ _⟩

theorem rangeError (live : Active s) :
    ∃ t, TemporalInvalid.Caught family s.time t.time ∧ Extends s t := by
  let o := TemporalInvalid.rangeObject family
  let t := s.add o none none
  have ext : Extends s t := DateInstant.extended _ _ _ _
  obtain ⟨unused,node,slot,_⟩ := s.time.push_state o none
  obtain ⟨_,err,own⟩ := (live.keep ext).good.clock.live.error
  exact ⟨t,⟨_,rfl,unused,node,slot,fun _ =>
    ⟨_,Search.parent node rfl rfl (.own err own),.data⟩⟩,ext⟩

theorem read (live : Active s) {n} (h : Holds s i (.instant n)) :
    Epoch s.time .instant i n := by
  have std : Stored DateInstant.target s.time i (.instant n) := ⟨h.valid,h.slot,h.node⟩
  exact TemporalDurationString.read_epoch live.good.clock std rfl rfl

structure Invalid (s t : Store) : Prop where
  executed : ∃ i, ∃ m : Store, DateRealm.Created DateInstantRealm.realm s.dates .invalid i m.dates ∧
    m.time.internal i = none ∧ DateInstantRealm.Bound m.dates i ∧
    Dates.enter m.dates (.object i) [] DateInstant.operation =
      some (.throwValue (.object m.dates.heap.nodes.length),t.dates) ∧
    TemporalInvalid.Caught DateInstant.target m.time t.time
  preserves : Extends s t

theorem invalid (live : Active s) : ∃ t, Invalid s t := by
  obtain ⟨i,m,fresh,clear,ext⟩ := DateInstant.fresh live.good (e:=.invalid) trivial
  obtain ⟨t,bound,entered,caught,post⟩ := DateInstant.rejected (live.keep ext).good fresh.holds
  exact ⟨t,⟨⟨i,m,fresh,clear,bound,entered,caught⟩,ext.trans post⟩⟩

end JsProof.Test262.DateInstantEdge

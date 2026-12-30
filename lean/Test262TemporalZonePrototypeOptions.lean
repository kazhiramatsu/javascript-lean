import Test262TemporalZonePrototypeHooks
import Test262TemporalPrecisionBag
import ObjectTemporalAddResult

/-!
The explicit largest unit is years. With no smallest unit or increment
override the resolution is one nanosecond, so balancing is exact. Add
in the UTC zone and measure the actual calendar months and remainder
between the starting and ending civil times.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Op Live Ready)
open TemporalPartialAccess (replace Outside)
variable {S : Type} {base w t u v : World Unit} {r : Realm} {f : Family}
  {i j a : ObjectId} {strict : Bool} {k : Key} {ks : List Key} {o : Object}
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
variable {s : Site}
open TemporalText (Fresh Returned)
variable {n : Int} {x : Input}
open Rounding (Civil)
open TemporalPrecision (Pristine Bag Seen)

def bag (i : ObjectId) : Bag :=
  .literal [(.relativeTo,.object i),(.largestUnit,.primitive (.text (ascii "years")))]

theorem clean (p : Boot strict s w) : Pristine (realm s) 23 w :=
  ⟨⟨{},p.frame.node 1 _ rfl (by decide),rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},p.frame.node 23 _ rfl (by decide),rfl,fun _ => rfl⟩⟩

structure Settings (s : Site) (i : ObjectId) (w : World Unit) (j : ObjectId) (t : World Unit) : Prop where
  fresh : w.heap.node j = none
  built : j = w.heap.nodes.length ∧ t = w.push ((bag i).object (realm s) 23) none
  order : Options.readOrder .round .duration = some [.get .largestUnit,.get .relativeTo,
    .get .roundingIncrement,.get .roundingMode,.get .smallestUnit,.validate .smallestUnit .all]
  read : ∀ k, Seen t j (bag i) k
  relative : (bag i).lookup .relativeTo = .object i
  years : (bag i).lookup .largestUnit = .primitive (.text (ascii "years"))
  defaults : (bag i).lookup .roundingIncrement = .undef ∧ (bag i).lookup .roundingMode = .undef ∧
    (bag i).lookup .smallestUnit = .undef

theorem options (i : ObjectId) (h : Pristine (realm s) 23 w) :
    ∃ j t, Settings s i w j t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w ((bag i).object (realm s) 23) none
  exact ⟨_,_,⟨fresh,⟨rfl,rfl⟩,rfl,TemporalPrecision.visible (h.more ext) node,rfl,rfl,
    rfl,rfl,rfl⟩,ext⟩

def rebalance (n : Int) (a : Civil) (d : Duration) : Option Duration := do
  let .zonedUTC k ← Add.compute (.zonedUTC n) false d | none
  let b ← Rounding.utc k
  Exact.calendar false a b

structure Balanced (n : Int) (a : Civil) (d e : Duration) : Prop where
  added : ∃ k b, Add.Added (.zonedUTC n) false d (.zonedUTC k) ∧ b.epoch = k ∧
    b.date.dateTime b.time = true ∧ Exact.Calendar false a b e
  valid : e.valid = true

theorem balanced {a d e} (h : rebalance n a d = some e) : Balanced n a d e := by
  unfold rebalance at h
  obtain ⟨v,add,h⟩ := Exact.next h
  split at h
  · next k =>
    obtain ⟨b,civil,diff⟩ := Exact.next h
    have ok := Rounding.utc_exact civil
    have result := Exact.exact_calendar diff
    refine ⟨⟨k,b,Add.computed add,ok.2,ok.1,result⟩,?_⟩
    obtain ⟨_,_,_,fields⟩ := result
    exact fields.valid
  · cases h

end JsProof.Test262.TemporalZonePrototype

import Test262TemporalDurationExcessFactory

/-!
Invoke the prototype action only after obtaining both operands. Copy the argument before optional negation and prove the exact RangeError is caught with both original operands unchanged.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}

def adjust (sub : Bool) (d : Duration) := if sub then negateDuration d else d

def signs (sub : Bool) (d : Duration) :=
  let q := adjust sub d
  decide (Resolution.save q = some q ∧ q.normalized = Rounding.orient sub d.normalized ∧
    DurationTime.largest q = DurationTime.largest d)

inductive Sign (r : Realm) (d : Duration) (w : World S) : Bool → World S → Prop where
  | retain : Sign r d w false w
  | reverse {j : ObjectId} {t : World S} : Make r w (.duration (negateDuration d)) j t → Sign r d w true t

structure Convert (r : Realm) (w : World S) (j : ObjectId) (b : Duration)
    (sub : Bool) (t : World S) : Prop where
  slot : Stored r w j (.duration b)
  copy : ∃ k u, k ≠ j ∧ Make r w (.duration b) k u ∧ Sign r b u sub t
  signed : Resolution.Saved (adjust sub b) (adjust sub b)
  exact : (adjust sub b).normalized = Rounding.orient sub b.normalized
  unit : DurationTime.largest (adjust sub b) = DurationTime.largest b

theorem convert (slot : Stored r w j (.duration b)) (ok : signs sub b = true) :
    ∃ t, Convert r w j b sub t ∧ w.extendsHeap t := by
  unfold signs at ok
  dsimp only at ok
  rw [decide_eq_true_eq] at ok
  have saved := Resolution.saved ok.1
  have valid : b.valid = true := slot.valid
  obtain ⟨k,u,fresh,_,ext⟩ := make_duration r w valid
  have ne : k ≠ j := by
    intro eq
    have missing := fresh.created.2.1
    rw [eq,slot.node] at missing
    cases missing
  cases sub with
  | false => exact ⟨_,⟨slot,⟨_,_,ne,fresh,.retain⟩,saved,ok.2.1,ok.2.2⟩,ext⟩
  | true =>
    obtain ⟨_,t,made,_,more⟩ := make_duration r u saved.output
    exact ⟨_,⟨slot,⟨_,_,ne,fresh,.reverse made⟩,saved,ok.2.1,ok.2.2⟩,World.append ext more⟩

structure Invoke (strict : Bool) (r : Realm) (w : World S) (i j : ObjectId)
    (a b : Duration) (sub : Bool) (stage : Stage) (t : World S) : Prop where
  known : (action sub).target.Listed
  resolves : Resolved strict w.heap r.root r.fn (action sub).target
  callable : r.calls r.fn = true
  slot : Stored r w i (.duration a)
  member : MemberLookup r (action sub) w i
  brand : Enters (action sub) w i [.object j]
  trace : ∃ u, Convert r w j b sub u ∧ Rejected a sub b stage ∧ Caught r u t
  unchanged : Stored r t i (.duration a) ∧ Stored r t j (.duration b)

theorem invoke (strict : Bool) (h : Context e sub w) (left : Stored e.base w i (.duration a))
    (right : Stored e.base w j (.duration b)) (sign : signs sub b = true)
    (reason : Rejected a sub b stage) :
    ∃ t, Invoke strict e.base w i j a b sub stage t ∧ w.extendsHeap t := by
  obtain ⟨u,copy,wu⟩ := convert right sign
  obtain ⟨t,caught,ut⟩ := TemporalInvalid.caught (h.keep wu).main
  have ext := World.append wu ut
  have ready : TemporalInvalid.Ready e.base w (action sub).family i := left.ready
  refine ⟨_,⟨?_,h.main.resolved strict,h.main.callable,left,
    ready.method h.main (by cases sub <;> rfl),TemporalInvalid.enters ready _,
    ⟨_,copy,reason,caught⟩,left.keep ext,right.keep ext⟩,ext⟩
  apply TemporalBuiltin.listed
  cases sub <;> decide

end JsProof.Test262.TemporalDurationExcess

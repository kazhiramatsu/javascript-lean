import Test262TemporalLimitsCheck

/-!
A constructor allocates the converted payload only after all range checks.
A comparison with the string first copies its remaining operand afterwards.
Differences may allocate one more object, or fail while selecting a
reference date. All exceptions are checked in the original Realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalLimits
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Attempt)
open ISO.Bounds (Stamp Policy Verdict Answer Reason)

variable {s : Site} {b : Option Fixture} {a : Attempt} {v : Stamp} {o : Verdict}
  {x : Text} {success : Bool} {p : Program}
open TemporalText (Bound)
open TemporalInvalid (Caught BeforeString)
variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {strict : Bool}

def Created (r : Realm) (w : World S) (v : Payload) (t : World S) : Prop :=
  ∃ j, w.create r.prototype v = some (j,t) ∧ w.Created r.prototype v j t

theorem created (r : Realm) (w : World S) {value : Payload} (ok : value.valid = true) :
    ∃ t, Created r w value t ∧ w.extendsHeap t := by
  obtain ⟨i,t,hit,slots⟩ := World.created w r.prototype ok
  exact ⟨t,⟨i,hit,slots⟩,slots.2.2.2.2.2.2⟩

def Tail (r : Realm) (w : World S) (a : Attempt) (i : ObjectId) (t : World S) : Prop :=
  match a with
  | .compare true .bound => BeforeString r w i false t
  | _ => w = t

theorem tail (stored : Bound r w s b i) (h : a.admitted s b = true) :
    ∃ t, Tail r w a i t ∧ w.extendsHeap t := by
  cases a with
  | compare first other =>
    cases first <;> cases other <;> try exact ⟨_,rfl,World.unchanged _⟩
    rw [Attempt.admitted,Bool.and_eq_true] at h
    exact TemporalInvalid.before false (stored.ready h.2)
  | _ => exact ⟨_,rfl,World.unchanged _⟩

inductive Finish (r : Realm) (w : World S) : Verdict → World S → Prop where
  | instanceValue : Finish r w (.normal .instanceValue) w
  | comparison {n} : n = -1 ∨ n = 0 ∨ n = 1 → Finish r w (.normal (.comparison n)) w
  | equal {answer} : Finish r w (.normal (.same answer)) w
  | duration {d t} : Created r w (.duration d) t → Finish r w (.normal (.difference d)) t
  | range {e t} : Caught r w t → Finish r w (.range e) t

theorem finish (pre : Live r s w) (valid : o.valid = true) :
    ∃ t, Finish r w o t ∧ w.extendsHeap t := by
  cases o with
  | range e =>
    obtain ⟨_,catcher,pres⟩ := TemporalInvalid.caught pre
    exact ⟨_,.range catcher,pres⟩
  | normal answer =>
    cases answer with
    | instanceValue => exact ⟨_,.instanceValue,World.unchanged _⟩
    | comparison n => exact ⟨_,.comparison (of_decide_eq_true valid),World.unchanged _⟩
    | same ans => exact ⟨_,.equal,World.unchanged _⟩
    | difference d =>
      obtain ⟨_,made,pres⟩ := created r w (value := .duration d) valid
      exact ⟨_,.duration made,pres⟩

inductive Delivered (r : Realm) (w : World S) (s : Site) (b : Option Fixture)
    (i : ObjectId) (a : Attempt) (v : Stamp) : Verdict → World S → Prop where
  | early {e t} : v.reason = some e → Caught r w t →
      Delivered r w s b i a v (.range e) t
  | late {u z out t} : v.reason = none → Created r w v.payload u → Tail r u a i z →
      Bound r z s b i → apply s (actual b) v a = some out → Finish r z out t →
      Delivered r w s b i a v out t

theorem delivered (pre : Live r s w) (stored : Bound r w s b i)
    (h : CheckedCall s b x success a v o) :
    ∃ t, Delivered r w s b i a v o t ∧ w.extendsHeap t := by
  cases h.result with
  | early e =>
    obtain ⟨_,thrown,pres⟩ := TemporalInvalid.caught pre
    exact ⟨_,.early e thrown,pres⟩
  | computed good hit =>
    have ok := ISO.Bounds.valid_iff.mpr good
    rw [Stamp.valid,Bool.and_eq_true] at ok
    obtain ⟨u,made,wu⟩ := created r w ok.2
    obtain ⟨z,rest,uz⟩ := tail (stored.preserved wu) h.admitted
    have wz := World.append wu uz
    obtain ⟨_,done,zt⟩ := finish (pre.preserved wz) h.valid
    exact ⟨_,.late good made rest (stored.preserved wz) hit done,World.append wz zt⟩

end JsProof.Test262.TemporalLimits

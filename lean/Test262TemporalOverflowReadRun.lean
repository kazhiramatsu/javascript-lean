import Test262TemporalOverflowReadEarly

/-!
Every execution starts in a realm with distinct TypeError and RangeError constructors. Their actual instances are caught and the same result and proxy remain present after the final error.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}
open TemporalObserved (Handles Installed install)
variable {strict : Bool} {j k : ObjectId} {q : World S}

def Run (strict : Bool) (r : Realm) (e : TypeErrorInfo) (x : Series) (w t : World S) :=
  ∃ v events a d i j k start one two next last,
    Accepted x v events ∧ Sequence x v events ∧
    Installed r x.bag (labels x) w a d i start ∧
    Successful strict r x events v a d i j start one ∧
    Lookup strict r x.family one ∧ Caught r e one two .type ∧ Empty r two next ∧
    Failure strict r e x events d i k next last t ∧
    Ready r t x.family j ∧ Handles x.bag (labels x) t a d i ∧ w.extendsHeap t

theorem run (strict : Bool) (ctx : Context r e x.family w) (ok : approved x = true) :
    ∃ t, Run strict r e x w t := by
  obtain ⟨v,events,h⟩ := accepted ok
  obtain ⟨a,d,i,start,setup,handles,init⟩ := install r w x.bag h.size
  obtain ⟨j,one,success⟩ := success strict (ctx.keep init) h handles
  have same := (ctx.keep init).keep success.later
  obtain ⟨two,err,ex⟩ := TemporalTypes.caught same.global .type
  obtain ⟨next,compare,reset⟩ := empty r two
  have middle := World.append ex reset
  obtain ⟨k,last,t,fail⟩ := failure strict (same.keep middle) h (success.retained.later middle)
  have after := World.append middle fail.later
  exact ⟨t,v,events,a,d,i,j,k,start,one,two,next,last,h,h.sequence,setup,success,
    same.global.site.resolved strict,err,compare,fail,success.made.preserved after,
    success.retained.later after,World.append init (World.append success.later after)⟩

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (w t : World S) : Program → Prop
  | .malformed opt f text => Early strict r e w t opt f text
  | .calls x => Run strict r e x w t

def Verified (strict : Bool) (p : Program) :=
  (site p.family).target.Listed ∧ ∀ (S : Type) r e (w : World S),
    Context r e p.family w → ∃ t, Executed strict r e w t p

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  refine ⟨TemporalBuiltin.listed ok.1,?_⟩
  intro S r e w ctx
  cases p with
  | malformed form f text => exact early (f := f) (s := text) strict form ctx ok.2
  | calls x => exact run (x := x) strict ctx ok.2

theorem realized (ok : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Context r e p.family w ∧ Executed strict r e w t p := by
  obtain ⟨r,e,w,ctx⟩ := possible p.family
  obtain ⟨t,exec⟩ := ok.2 _ _ _ _ ctx
  exact ⟨r,e,w,t,ctx,exec⟩

end JsProof.Test262.TemporalOverflowRead

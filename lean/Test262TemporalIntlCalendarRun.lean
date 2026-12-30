import Test262TemporalIntlCalendarRead

/-!
The first caught exception leaves the original pair, second row and
Temporal receivers available. The second exception is caught on the
extended heap, and the loop exits after consulting the final length.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (HasSlot)

structure Iteration (strict : Bool) (r : Realm) (a : Intrinsics) (p : Program) (ids : Refs)
    (outer pos row : Nat) (f : Service) (i : ObjectId) (w t : World S) : Prop where
  binding : Destructured strict p.site.method w outer pos row f i
  result : Throws strict r a p ids f i w t

def Executed (strict : Bool) (r : Realm) (a : Intrinsics) (p : Program)
    (w t : World S) :=
  ∃ d u v z ids, Prepared strict r a w u d ∧ Setup strict r u p.params ids v ∧
    Iteration strict r a p ids d.outer 0 d.firstRow .formatter d.format v z ∧
    Iteration strict r a p ids d.outer 1 d.secondRow .locale d.locale z t ∧
    lengthRead t d.outer ∧ Saved a t d ∧ Held r t p.params ids ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} (r : Realm) (a : Intrinsics) (w : World S), Live r a p.site w →
    ∃ t, Executed strict r a p w t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true] at ok
  intro S r a w live
  obtain ⟨u,d,table,wu⟩ := prepare strict live
  obtain ⟨ids,v,init,held,uv⟩ := setup strict (live.later wu) ok.2
  have start := table.saved.later uv
  have dispatch := (live.later wu).later uv
  obtain ⟨z,first,vz⟩ := throws strict ok.1 dispatch held start.first
  have next := start.later vz
  obtain ⟨t,second,zt⟩ := throws strict ok.1 (dispatch.later vz) (held.later vz) next.second
  have done := next.later zt
  have vt := World.append vz zt
  exact ⟨t,d,u,v,z,ids,table,init,
    ⟨(destructure strict p.site.method start).1,first⟩,
    ⟨(destructure strict p.site.method next).2.1,second⟩,
    (destructure strict p.site.method done).2.2,done,held.later vt,
    World.append wu (World.append uv vt)⟩

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ r a, ∃ w t : World Unit, Live r a p.site w ∧ Executed strict r a p w t := by
  have live := Sample.live p.site
  obtain ⟨t,exec⟩ := ok _ _ _ live
  exact ⟨_,_,_,t,live,exec⟩

end JsProof.Test262.TemporalIntlCalendar

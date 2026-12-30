import Test262TemporalCalendarMismatchRead

/-!
Each constructor and both const bindings resolve in the same realm as
the method and its error constructor. The quantified host supports
both calendar names. A concrete realm witnesses all premises.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Ready Enters MemberLookup)
open TemporalBuiltin (Bound bound)
open TemporalFuture (calendarIndex)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)

def Support (h : Host) (x y : Entry) := Available h x ∧ Available h y

structure Base (r : Realm) (p : Pair) (w : World S) : Prop where
  live : Live r p.site w
  ctor : r.calls r.ctor = true

def Executed (host : Host) (strict : Bool) (r : Realm) (p : Pair) (x y : Entry) (ids : Slots)
    (w t : World S) :=
  let stem := prefixName p.left.family
  Support host x y ∧ ∃ i u j v,
    TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.left.family.name) ∧
    Made r w ids x i u ∧ Bound strict (stem ++ "1") i ∧
    TemporalBuiltin.Resolved strict u.heap r.root r.ctor (.ctor p.right.family.name) ∧
    Made r u (attach ids i x.calendar) y j v ∧ Bound strict (stem ++ "2") j ∧
    Rejected strict r p.site v (attach (attach ids i x.calendar) j y.calendar) i j x y t ∧
    w.extendsHeap t

def Verified (strict : Bool) (p : Pair) :=
  ∃ x y, Checked p x y ∧
    ∀ {S} (h : Host) (r : Realm) (ids : Slots) (w : World S),
      Support h x y → Base r p w → ∃ t, Executed h strict r p x y ids w t

theorem verified {p : Pair} (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨x,y,h⟩ := checked ok
  refine ⟨x,y,h,?_⟩
  intro S host r ids w available base
  obtain ⟨i,u,a,wu⟩ := make r w ids h.left.valid
  obtain ⟨j,v,b,uv⟩ := make r u (attach ids i x.calendar) h.right.valid
  have pre := base.live.preserved wu
  have proto : p.site.op.proto = true := by
    unfold Pair.site
    cases p.since <;> rfl
  obtain ⟨t,done,vt⟩ := rejected strict (pre.preserved uv) proto
    (a.stored.later b).2 b.stored h.left.family (h.right.family.trans h.second) h.family h.different
  refine ⟨t,available,i,u,j,v,TemporalBuiltin.resolved strict (.ctor base.live.first),a,bound _ _ _,
    ?_,b,bound _ _ _,done,World.append wu (World.append uv vt)⟩
  rw [h.second]
  exact TemporalBuiltin.resolved strict (.ctor pre.first)

theorem realized {p : Pair} {strict : Bool} (ok : Verified strict p) :
    ∃ x y r ids, ∃ w t : World Unit, Checked p x y ∧ Support CalendarId.all x y ∧
      Base r p w ∧ Executed CalendarId.all strict r p x y ids w t := by
  obtain ⟨x,y,h,run⟩ := ok
  have supported : Support CalendarId.all x y := ⟨represented h.left,represented h.right⟩
  have initial : Base TemporalInvalid.Example.realm p (TemporalInvalid.Example.world p.site) :=
    ⟨TemporalInvalid.Example.live _,rfl⟩
  obtain ⟨t,done⟩ := run _ _ (fun _ => none) _ supported initial
  exact ⟨x,y,_,_,_,_,h,supported,initial,done⟩

end JsProof.Test262.TemporalCalendarMismatch

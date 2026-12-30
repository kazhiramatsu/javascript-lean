import Test262TemporalInlineOptionsStep

/-!
Run both calls on one receiver. The second options object is fresh
relative to the first and the first result remains in scope. Construct
a concrete initial heap to witness the realm conditions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}
variable {func k : ObjectId} {form : Form} {fields : List Field}

structure Initial (r : Realm) (func : ObjectId) (s : Subject) (w : World S) : Prop where
  live : Live r s.site w
  clean : Clean r w
  parents : Parents r func w

def Executed (strict h : Bool) (r : Realm) (func : ObjectId) (p : Program) (w t : World S) :=
  ∃ i u j a v k b, TemporalDefault.Allocated r w p.subject.initial i u ∧
    Step strict h r func i p.subject u p.first j a v ∧
    Step strict h r func i p.subject v p.second k b t ∧
    j ≠ k ∧ (p.subject.site.op.proto → ∀ obj, Bindings strict obj i a b) ∧ w.extendsHeap t

def Verified (h strict : Bool) (p : Program) :=
  p.subject.site.target.Listed ∧ p.first.options = .empty ∧ p.second.options = .arrow ∧
    ∀ (S : Type) (r : Realm) (func : ObjectId) (w : World S),
      Initial r func p.subject w → ∃ t, Executed strict h r func p w t

theorem verified (ok : check h p) (strict : Bool) : Verified h strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨target,init⟩,first,second⟩,one⟩,two⟩ := ok
  refine ⟨TemporalBuiltin.listed target,first,second,?_⟩
  intro S r func w start
  obtain ⟨i,u,alloc,slot,wu⟩ := TemporalDefault.allocate r w init
  have ctx : Context r p.subject i u :=
    ⟨start.live.preserved wu,start.clean.preserved wu,slot⟩
  have parents := start.parents.keep wu
  obtain ⟨j,a,v,left⟩ := step strict ctx parents (.inl first) one
  obtain ⟨k,b,t,right⟩ := step strict (ctx.keep left.later) (parents.keep left.later)
    (.inr second) two
  refine ⟨t,i,u,j,a,v,k,b,alloc,left,right,?_,fun _ obj => bindings strict obj i a b,
    World.append wu (World.append left.later right.later)⟩
  intro eq
  have no := right.vacant
  rw [← eq,left.keeps] at no
  cases no

open TemporalInvalid.Example in
theorem possible (s : Subject) : ∃ r func, ∃ w : World Unit, Initial r func s w := by
  let parent : Object := {prototype := some realm.objectProto}
  obtain ⟨_,node,_,e⟩ := World.push_state (world s.site) parent none
  refine ⟨realm,_,_,(live s.site).preserved e,?_,⟨?_,⟨_,node,rfl,fun _ => rfl⟩⟩⟩
  · exact ⟨{},rfl,rfl,fun _ => rfl⟩
  · exact ⟨{},rfl,rfl,fun _ => rfl⟩

theorem realized {strict : Bool} (ok : Verified h strict p) :
    ∃ r func, ∃ w t : World Unit, Initial r func p.subject w ∧ Executed strict h r func p w t := by
  obtain ⟨r,func,w,live⟩ := possible p.subject
  obtain ⟨t,h⟩ := ok.2.2.2 _ _ _ _ live
  exact ⟨r,func,w,t,live,h⟩

end JsProof.Test262.TemporalInlineOptions

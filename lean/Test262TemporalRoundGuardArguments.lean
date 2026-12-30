import Test262TemporalRoundGuardRealm

/-!
Create an actual options object only when one was supplied. Resolve
the method and check the receiver on the corresponding heaps. An
abrupt option read prevents later reads.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (Global TypeErrorInfo Fault)
open TemporalPrecision (Bag Pristine Seen)
open TemporalRound (Point Held Created)
open Objects.Temporal.RoundGuard (Fields Settings Decision Problem Edge)
open Objects.Temporal.Options (Measure Field)
open TemporalTransfer (Bound bound)
variable {S : Type} {r : Realm} {e : TypeErrorInfo} {f : Family}
  {w t u z : World S} {p : Point} {i j fn : ObjectId} {strict : Bool}
  {a : Source} {b : Bag} {q : Query} {o : Fields} {s : Settings}

def args (j : ObjectId) : Bag → List V
  | .absent => []
  | .missing => [.undef]
  | .literal _ | .emptyFunction => [.object j]

def order : Decision → List Field
  | .reject .increment => [.roundingIncrement]
  | .reject .mode => [.roundingIncrement,.roundingMode]
  | _ => [.roundingIncrement,.roundingMode,.smallestUnit]

inductive Trace (w : World S) (j : ObjectId) (b : Bag) : List Field → Prop
  | done : Trace w j b []
  | more {k ks} : Seen w j b k → Trace w j b ks → Trace w j b (k::ks)

theorem trace (get : ∀ k, Seen w j b k) (ks : List Field) : Trace w j b ks := by
  induction ks with
  | nil => exact .done
  | cons k _ ih => exact .more (get k) ih

structure Argument (r : Realm) (fn : ObjectId) (b : Bag) (w : World S)
    (j : ObjectId) (t : World S) : Prop where
  before : TemporalPrecision.Before r fn b w j t
  empty : b.supplied = false → args j b = [] ∨ args j b = [.undef]
  prepared : b.supplied = true → t.heap.node j = some (b.object r fn) ∧
    t.internal j = none ∧ ∀ k, Seen t j b k

theorem argument (clean : Pristine r fn w) (b : Bag) :
    ∃ j t, Argument r fn b w j t ∧ w.extendsHeap t := by
  cases supplied : b.supplied with
  | false =>
    refine ⟨0,w,⟨?_,?_,?_⟩,World.unchanged _⟩
    · rw [TemporalPrecision.Before,supplied]; rfl
    · intro _
      cases b <;> first | exact .inl rfl | exact .inr rfl | cases supplied
    · intro h
      rw [h] at supplied
      cases supplied
  | true =>
    obtain ⟨fresh,node,blank,ext⟩ := World.push_state w (b.object r fn) none
    refine ⟨_,_,⟨?_,?_,fun _ => ⟨node,blank,TemporalPrecision.visible (clean.more ext) node⟩⟩,ext⟩
    · rw [TemporalPrecision.Before,supplied,ite_eq_left rfl]
      exact ⟨fresh,rfl,rfl⟩
    · intro h
      rw [h] at supplied
      cases supplied

structure Began (strict : Bool) (r : Realm) (fn : ObjectId) (p : Point) (i : ObjectId)
    (w : World S) (b : Bag) (j : ObjectId) (t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  receiver : Held r w p i
  method : TemporalInvalid.MemberLookup r p.site w i
  callable : r.calls r.fn = true
  supplied : Argument r fn b w j t
  brand : TemporalInvalid.Enters p.site t i (args j b)
  actual : t.internal i = some p.payload

theorem beginCall (strict : Bool) (h : Home r e fn p.payload.family w)
    (base : Held r w p i) (b : Bag) :
    ∃ j t, Began strict r fn p i w b j t ∧ w.extendsHeap t := by
  obtain ⟨j,t,set,ext⟩ := argument h.clean b
  have post := base.more ext
  have live : Live r p.site w := h.ready.site
  exact ⟨j,t,⟨live.resolved strict,base,base.ready.method live rfl,live.callable,set,
    TemporalInvalid.enters (s := p.site) post.ready _,post.slot⟩,ext⟩

end JsProof.Test262.TemporalRoundGuard

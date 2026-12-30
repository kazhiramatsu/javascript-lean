import Test262TemporalDisplayUnitsCheck

/-!
The two function calls use different receivers. The negative callback still sees the first one. Neither a successful display nor any of the caught errors invalidates its slots.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open TemporalDisplayPlural (Built build supported str compute query answer)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool} {row : Row} {table : Table} {rows : List Row} {p : Program}
variable {vs : List V} {val : V} {b : World S}

def Run (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (w z : World S) :=
  ∃ i v h j other t a b,
    Phase strict r fn p.first p.one v i w h ∧ Bound strict p.receiver (.object i) ∧
    Phase strict r fn p.second p.two other j h t ∧ i ≠ j ∧
    TemporalTypes.Literal r t (p.invalid.map str) a b ∧ Bound strict "notValid" (.object a) ∧
    Reads b.heap a lengthKey (.primitive (.number (.ofNat (p.invalid.map str).length))) ∧
    Rejects strict r v i a (p.invalid.map str).length 0 p.invalid b z ∧
    Saved r z v i ∧ Saved r z other j ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  (site p.first.family).target.Listed ∧
    ∀ (S : Type) r fn (w : World S), Live r (site p.first.family) w → Pristine r fn w →
      ∃ z, Run strict r fn p w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have tests := checked ok
  refine ⟨tests.listed,?_⟩
  intro S r fn w live clean
  obtain ⟨v,other,fst,snd,one,two,bad⟩ := tests.cases
  obtain ⟨i,h,first,ctx,wh⟩ := phase strict live clean fst one
  have next := live.preserved wh
  rw [tests.family] at next
  obtain ⟨j,t,second,alt,ht⟩ := phase strict next ctx.clean snd two
  have distinct : i ≠ j := by
    obtain ⟨_,made,_⟩ := second
    have absent := made.stored.2.1
    obtain ⟨_,_,_,_,present⟩ := ctx.saved.ready
    intro same
    rw [← same,present] at absent
    cases absent
  obtain ⟨a,b,lit,ready,tb⟩ := TemporalTypes.literal r t tests.size
  have hb := World.append ht tb
  obtain ⟨z,denied,bz⟩ := rejected strict (ctx.keep hb) ready bad
  have hz := World.append hb bz
  exact ⟨z,i,v,h,j,other,t,a,b,first,bound _ _ _,second,distinct,lit,bound _ _ _,
    (ready.2 _ (World.unchanged _)).1,denied,ctx.saved.keep hz,
    alt.saved.keep (World.append tb bz),World.append wh hz⟩

theorem realized (ok : Verified strict p) :
    ∃ r fn, ∃ w : World Unit, Live r (site p.first.family) w ∧ Pristine r fn w ∧
      ∃ z, Run strict r fn p w z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness (site p.first.family)
  exact ⟨r,fn,w,live,clean,ok.2 _ _ _ _ live clean⟩

end JsProof.Test262.TemporalDisplayUnits

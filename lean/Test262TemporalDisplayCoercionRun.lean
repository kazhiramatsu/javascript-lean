import Test262TemporalDisplayCoercionCheck

/-!
Thread the heap through six distinct exceptions and the final successful
call. The loop omits the ordinary numeric sample by construction.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CoerceOption (Sample Plan negatives fault)
open Objects.Temporal.Options (Field ascii)
open TemporalStringOption (Clear Walk Entry Bound Setup)
open TemporalRound (Point Converted)
open TemporalInvalid (Realm Site)
open TemporalTypes (Global TypeErrorInfo)
open TemporalLex (take word string arrow Reader)
variable {p : Program} {a : Point} {r : Realm} {e : TypeErrorInfo} {i : ObjectId}
variable {S : Type} {strict : Bool} {w t z : World S}

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (a : Point) (w z : World S) :=
  ∃ i h t, Setup r w p.source a none i [] h ∧
    TemporalStringPrecision.Bound strict p.name (.object i) ∧
    Walk strict r e p.source a none i [] samples h t ∧
    Observed strict r p a i t z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∃ a, Checked p a ∧
    ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
      Global r e p.source.site w → Clear r w → ∃ z, Executed strict r e p a w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨a,h⟩ := checked ok
  refine ⟨a,h,?_⟩
  intro S r e w g clean
  obtain ⟨i,start,made,held,ext⟩ := TemporalRound.create r w h.initial.valid
  have ctx : Bound r start p.source a none i [] := ⟨held,h.initial.family,True.intro,.none⟩
  obtain ⟨t,walk,step⟩ := TemporalStringOption.walk strict (g.preserved ext)
    (clean.preserved ext) ctx h.order samples (fun s mem => (nonnumeric s mem).1)
  have wt := World.append ext step
  obtain ⟨z,last,tz⟩ := observe strict (g.preserved wt) (clean.preserved wt) (ctx.later step) h
  exact ⟨z,i,start,t,.single rfl h.initial made,TemporalStringPrecision.bound _ _ _,
    walk,last,World.append wt tz⟩

open TemporalInvalid.Example in
theorem realized (v : Verified strict p) :
    ∃ r e a, ∃ w t : World Unit, Global r e p.source.site w ∧ Clear r w ∧
      Checked p a ∧ Executed strict r e p a w t := by
  obtain ⟨a,cert,go⟩ := v
  obtain ⟨_,node,_,pres⟩ := World.push_state (world p.source.site) (box "constructor" 9) none
  let start := (world p.source.site).push (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state start {} none
  have g : Global realm ⟨8,9⟩ p.source.site (start.push {} none) :=
    ⟨(live p.source.site).preserved (World.append pres later),
      ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩,by decide⟩
  have clean : Clear realm (world p.source.site) :=
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,fun _ => rfl⟩⟩
  have ready := clean.preserved (World.append pres later)
  obtain ⟨t,run⟩ := go Unit _ _ _ g ready
  exact ⟨_,_,a,_,t,g,ready,cert,run⟩

end JsProof.Test262.TemporalDisplayCoercion

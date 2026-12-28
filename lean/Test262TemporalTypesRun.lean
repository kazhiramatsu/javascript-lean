import Test262TemporalTypesProgram

/-!
The array is constructed first. Establish an execution of the full
nested loop in each admissible realm, preserving the initial heap
through every successful assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

def iteration (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (i : ObjectId)
    (x : V) (w t : World S) := Calls strict r e p.site i x p.attempts w t

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w t : World S) :=
  ∃ vs a i u v z y, Evaluate w p.samples vs u ∧ Literal r u vs a v ∧
    TemporalInvalid.Setup r v p.binding i z ∧ Context r e p.site z i ∧
    Initial strict r e p i z y ∧ Walk (iteration strict r e p i) a vs.length y 0 vs t ∧
    w.extendsHeap t

def Verified (strict : Bool) (p : Program) : Prop :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
    Global r e p.site w → Clean r w → ∃ t, Executed strict r e p w t

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {i : ObjectId} {a : Attempt} {x : V} {strict : Bool} {p : Program}

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r e w g clean
  let vs := realize w.symbol p.samples
  have small : vs.length ≤ Arrays.maxLength := by rw [show vs.length = _ from size _ _]; exact h.small
  obtain ⟨u,samples,wu⟩ := evaluate w p.samples
  obtain ⟨a,v,created,items,uv⟩ := literal r u small
  obtain ⟨i,z,setup,shared,vz⟩ := TemporalInvalid.setup r v (s := p.site) (b := p.binding) h.setup
  have wz := World.append wu (World.append uv vz)
  have ctx : Context r e p.site z i := by
    refine ⟨g.preserved wz,clean.preserved wz,?_⟩
    intro proto
    apply shared
    have yes := h.mode
    rw [matchesReceiver,ite_eq_left proto] at yes
    exact yes
  obtain ⟨y,first,zy⟩ := initial strict ctx h
  have tests : vs.all (wrong (parameter p.site)) = true :=
    (rejected _ _ _).trans h.wrongType
  have each : ∀ x u, y.extendsHeap u → wrong (parameter p.site) x = true →
      ∃ t, iteration strict r e p i x u t ∧ u.extendsHeap t := by
    intro x u later bad
    exact calls strict (ctx.preserved (World.append zy later)) bad h.accepted
  obtain ⟨t,loop,yt⟩ := walk _ _ (items.later (World.append vz zy)) each tests
  exact ⟨t,vs,a,i,u,v,z,y,samples,created,setup,ctx,first,loop,World.append wz (World.append zy yt)⟩

open TemporalInvalid.Example in
theorem realized (v : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Clean r w ∧ Executed strict r e p w t := by
  obtain ⟨_,node,_,pres⟩ := World.push_state (world p.site) (box "constructor" 9) none
  let start := (world p.site).push (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state start {} none
  have g : Global realm ⟨8,9⟩ p.site (start.push {} none) :=
    ⟨(live p.site).preserved (World.append pres later),
      ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩,by decide⟩
  have clean : Clean realm (world p.site) := ⟨{},rfl,rfl,fun _ => rfl⟩
  have ready := clean.preserved (World.append pres later)
  obtain ⟨t,run⟩ := v.2 Unit _ _ _ g ready
  exact ⟨_,_,_,t,g,ready,run⟩

end JsProof.Test262.TemporalTypes

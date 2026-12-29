import Test262TemporalStringOptionInline
import Test262TemporalStringOptionLoop

/-!
A complete string-option helper invocation in one Script mode.
Quantify over compatible calling realms and also construct a witness
to ensure that the hypotheses are satisfiable.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Converted Held Created)
open TemporalTypes (Global TypeErrorInfo)
open Rounding (Mode)

variable {p : Program} {a b : Point} {out : Output} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (m : Mode) (u : Text) (a : Point) (arg : Option Point) (out : Output) (w z : World S) :=
  ∃ i args t v,
    Setup r w p a arg i args t ∧ Walk strict r e p a arg i args negatives t v ∧
      Returns strict r p a arg i args m u out v z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∃ m u a arg out, Checked p m u a arg out ∧
    ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
      Global r e p.site w → Clear r w → ∃ z, Executed strict r e p m u a arg out w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨m,u,a,arg,out,h⟩ := checked ok
  refine ⟨m,u,a,arg,out,h,?_⟩
  intro S r e w g clean
  obtain ⟨i,args,t,init,ctx,wt⟩ := setup r w h.evaluation
  obtain ⟨v,stop,tv⟩ := walk strict (g.preserved wt) (clean.preserved wt) ctx h.order
    negatives (fun _ mem => mem)
  have wv := World.append wt tv
  obtain ⟨z,last,vz⟩ := returns strict (g.preserved wv) (clean.preserved wv) (ctx.later tv) h
  exact ⟨z,i,args,t,v,init,stop,last,World.append wv vz⟩

open TemporalInvalid.Example in
theorem realized (v : Verified strict p) :
    ∃ r e m u a arg out, ∃ w t : World Unit, Global r e p.site w ∧ Clear r w ∧
      Checked p m u a arg out ∧ Executed strict r e p m u a arg out w t := by
  obtain ⟨m,u,a,arg,out,cert,go⟩ := v
  obtain ⟨_,node,_,pres⟩ := World.push_state (world p.site) (box "constructor" 9) none
  let start := (world p.site).push (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state start {} none
  have g : Global realm ⟨8,9⟩ p.site (start.push {} none) :=
    ⟨(live p.site).preserved (World.append pres later),
      ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩,by decide⟩
  have clean : Clear realm (world p.site) :=
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,fun _ => rfl⟩⟩
  have ready := clean.preserved (World.append pres later)
  obtain ⟨t,run⟩ := go Unit _ _ _ g ready
  exact ⟨_,_,m,u,a,arg,out,_,t,g,ready,cert,run⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalStringOption

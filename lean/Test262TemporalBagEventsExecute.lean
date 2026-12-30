import Test262TemporalBagEventsCall

/-!
Replay a checked program from any live realm. The result is a new
Temporal object, distinct from the original receiver. Source-declared
result bindings and receiver bindings are checked in both Script modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (TypeErrorInfo Global)
open TemporalOptions.Read (strings)
open TemporalTypes (Part durationKeys negateDuration)
open TemporalInvalid (New MemberLookup Enters)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Caught caught CreatedDuration createDuration)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {p : Program} {v y : Payload} {w u m t : World S}

def Tail (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (v : Payload)
    (i j : ObjectId) (w t : World S) :=
  match p.kind with
  | .duration => w = t
  | .time _ | .epoch _ => Bound strict "result" (.object j) ∧ w = t
  | .civil _ _ => Retry r e p v i w t

theorem finish (strict : Bool) (j : ObjectId) (recv : Receiver r p v i w)
    (ready : Global r e p.site w) (h : Evaluation p v y) :
    ∃ t, Tail strict r e p v i j w t ∧ w.extendsHeap t := by
  unfold Tail
  cases p.kind with
  | duration => exact ⟨_,rfl,World.unchanged _⟩
  | time | epoch => exact ⟨_,⟨bound _ _ _,rfl⟩,World.unchanged _⟩
  | civil => exact retry recv ready h

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w t : World S) :=
  ∃ v y i j a u m, Evaluation p v y ∧ New r w p.input i a ∧
    Bound strict "instance" (.object i) ∧ Receiver r p v i a ∧
    Started r p v i a u ∧ FirstReturn r p v y u j m ∧ i ≠ j ∧ m.internal j = some y ∧
    Tail strict r e p v i j m t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r e} {w : World S}, Global r e p.site w → ∃ t, Executed strict r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨v,y,h⟩ := evaluated ok
  intro S r e w global
  obtain ⟨i,a,made,grow⟩ := World.created w r.prototype (v := v) h.valid.2.2.2
  have wa := grow.2.2.2.2.2.2
  have family : v.family = p.site.family := h.valid.2.2.1
  have recv : Receiver r p v i a :=
    ⟨⟨v,grow.2.2.2.1,family,grow.1,by rw [← family]; exact grow.2.2.1⟩,grow.2.2.2.1⟩
  obtain ⟨u,start,au⟩ := beginCall recv (global.preserved wa) h
  obtain ⟨j,m,output,um⟩ := returned r u h
  have separate : i ≠ j := by
    intro eq
    have absent := output.2.2.2.2.1
    rw [← eq,(au.2 _ _ grow.2.2.1).1] at absent
    cases absent
  have am := World.append au um
  have wm := World.append wa am
  obtain ⟨t,last,mt⟩ := finish strict j (recv.later am) (global.preserved wm) h
  exact ⟨t,v,y,i,j,a,u,m,h,⟨v,h.source,h.valid,made,grow⟩,bound _ _ _,recv,start,output,
    separate,output.2.2.2.2.2.2.1,last,World.append wm mt⟩

theorem realized {strict} (h : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Executed strict r e p w t := by
  obtain ⟨r,e,w,global⟩ := TemporalTypes.possible p.site
  obtain ⟨t,run⟩ := h global
  exact ⟨r,e,w,t,global,run⟩

end JsProof.Test262.TemporalBagEvents

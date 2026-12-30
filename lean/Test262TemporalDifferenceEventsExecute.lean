import Test262TemporalDifferenceEventsCall

/-!
Every optional second call has identical inputs but must reread
the options before producing a zero duration. The final null retry
reuses the original instance with its slots preserved.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDifferenceEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open Options (Measure Field)
open Carry (Params Config)
open TemporalDisplayEvents (reads)
open TemporalFieldEvents (Fresh)
open TemporalTypes (CreatedDuration createDuration caught)
open TemporalBagEvents (RejectedNull)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t : World S} {id : ObjectId}
  {p : Program} {a : Payload} {cfg : Params}

def Second (r : Realm) (p : Program) (a : Payload) (cfg : Params) (id : ObjectId)
    (w t : World S) :=
  match p.second with
  | none => w = t
  | some q => ∃ j, First r p a cfg id w q true j t

theorem second (live : Global r e p.site w) (recv : Receiver r p a id w)
    (ev : Evaluation p a cfg) :
    ∃ t, Second r p a cfg id w t ∧ w.extendsHeap t := by
  unfold Second
  cases again : p.second with
  | none => exact ⟨_,rfl,World.unchanged _⟩
  | some q =>
    obtain ⟨j,u,run,grow⟩ := first live recv ev.reads (ev.identical q again)
    exact ⟨u,⟨j,run⟩,grow⟩

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w t : World S) :=
  ∃ a cfg i j c u m, Evaluation p a cfg ∧ New r w p.input i c ∧
    Bound strict "instance" (.object i) ∧
    First r p a cfg i c p.first false j u ∧ (p.keep = true → Bound strict "result" (.object j)) ∧
    Second r p a cfg i u m ∧ Retry r e p a i m t ∧ Receiver r p a i t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r e} {w : World S}, Global r e p.site w → ∃ t, Executed strict r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨a,cfg,ev⟩ := evaluated ok
  intro S r e w global
  obtain ⟨i,c,allocated,state⟩ := w.created r.prototype (v := a) ev.valid.2.2.2
  have wc := state.2.2.2.2.2.2
  have eq : a.family = p.site.family := ev.valid.2.2.1
  have recv : Receiver r p a i c :=
    ⟨⟨a,state.2.2.2.1,eq,state.1,by rw [← eq]; exact state.2.2.1⟩,state.2.2.2.1⟩
  have live := global.preserved wc
  obtain ⟨j,u,done,cu⟩ := first live recv ev.reads ev.first
  obtain ⟨m,next,um⟩ := second (live.preserved cu) (recv.preserved cu) ev
  have cm := World.append cu um
  obtain ⟨t,last,mt⟩ := retry (live.preserved cm) (recv.preserved cm) ev
  have ct := World.append cm mt
  exact ⟨t,a,cfg,i,j,c,u,m,ev,⟨a,ev.input,ev.valid,allocated,state⟩,bound _ _ _,done,
    fun _ => bound _ _ _,next,last,recv.preserved ct,World.append wc ct⟩

theorem realized {strict} (h : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Executed strict r e p w t := by
  obtain ⟨r,e,w,global⟩ := TemporalTypes.possible p.site
  obtain ⟨t,run⟩ := h global
  exact ⟨r,e,w,t,global,run⟩

end JsProof.Test262.TemporalDifferenceEvents

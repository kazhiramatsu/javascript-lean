import Test262TemporalFieldOrderSetup

/-!
From source to the caught RangeError and the final comparison.
Run the proxy and conversion machinery before checking the field
combination. The result carries the reason for failure and the entire
log. Neither the expected labels nor the diagnostic message select
the reason.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldOrder
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open Objects.Temporal.FieldOrder
open TemporalTypes (Clean)
open TemporalObserved (Handles Installed agrees agrees_iff unfoldReads results)
variable {p : Program} {strict : Bool} {S : Type} {r : Realm} {w z t : World S}

def run (p : Program) (log : List Event) : Option (Reason × List Event) := do
  let (_,events) ← unfoldReads p.bag (settings p.site.family) log
  let fault ← failure p
  return (fault,events)

theorem executed {events reason} (gets : Validated p.bag (settings p.site.family) events)
    (bad : Invalid p reason) (log : List Event) :
    run p log = some (reason,log ++ events) := by
  rw [run,project gets,invalid_iff.mpr bad]
  rfl

theorem Checked.result (h : Checked p) :
    ∃ reason events, Invalid p reason ∧ Validated p.bag (settings p.site.family) events ∧
      events.filterMap access = settings p.site.family ∧ (∀ log, run p log = some (reason,log ++ events)) ∧
      agrees (events.map Event.label) p.expected = true := by
  obtain ⟨ev,bad,gets,proof,eq⟩ := h.trace
  exact ⟨bad,ev,proof,gets,gets.order,executed gets proof,agrees_iff.mpr eq⟩

structure Finished (r : Realm) (p : Program) (z t : World S) (a d i : ObjectId) : Prop where
  visible : Handles p.bag p.labels z a d i
  reason : ∃ err log, Invalid p err ∧ Validated p.bag (settings p.site.family) log ∧
    log.filterMap access = settings p.site.family ∧ run p [] = some (err,log) ∧
    agrees (log.map Event.label) p.expected = true
  caught : TemporalInvalid.Caught r z t
  retained : Handles p.bag p.labels t a d i

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ a d i x j u v z, Installed r p.bag p.labels w a d i u ∧
    Invoke strict r p u v z x j i ∧ Finished r p z t a d i ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → Clean r w → ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live clean
  obtain ⟨a,d,i,u,installed,handles,wu⟩ := TemporalObserved.install r w p.bag h.size
  obtain ⟨x,j,v,z,called,uz⟩ := invoke strict i h (live.preserved wu) (clean.preserved wu)
  have wz := World.append wu uz
  have visible := handles.later uz
  obtain ⟨err,events,bad,gets,order,done,eq⟩ := h.result
  obtain ⟨t,trap,zt⟩ := TemporalInvalid.caught (live.preserved wz)
  exact ⟨t,a,d,i,x,j,u,v,z,installed,called,
    ⟨visible,⟨err,events,bad,gets,order,done [],eq⟩,trap,visible.later zt⟩,
    World.append wz zt⟩

theorem nonempty (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧ Executed strict r p w t := by
  have pre := TemporalInvalid.Example.live p.site
  have clean : Clean TemporalInvalid.Example.realm (TemporalInvalid.Example.world p.site) :=
    ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨_,done⟩ := h.2 _ _ _ pre clean
  exact ⟨_,_,_,pre,clean,done⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalFieldOrder

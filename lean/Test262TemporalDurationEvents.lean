import Test262TemporalDurationEventsRead

/-!
Duration.from and Duration.prototype.with return a fresh object whose
internal duration is observed by the complete assertDuration helper.
The method call requires a branded receiver allocated in the same realm.
The static call resolves directly on the constructor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationEvents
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
open TemporalBagEvents (component present operand usable durationReads DurationInput)
open TemporalFieldEvents (Instance Handlers Available Setup prepare begins Start Fresh)

variable {S : Type} {p : Program} {r : Realm} {v : Payload} {w t : World S} {i j : ObjectId}

def Lookup (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) (w : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target ∧ r.calls r.fn = true ∧
    (p.arg.isSome = true → MemberLookup r p.site w i ∧ ∀ args, Enters p.site w i args)

theorem lookup (strict : Bool) (live : Live r p.site w)
    {h} (a : Available r h w .duration i p.receiver) :
    Lookup strict r p i w := by
  refine ⟨live.resolved strict,live.callable,?_⟩
  cases p with
  | mk arg b log answer =>
    cases arg with
    | none => intro bad; cases bad
    | some input =>
      change Available r h w .duration i (some ⟨input,[]⟩) at a
      cases a with
      | update _ eq recv => exact fun _ => recv.lookup eq live

def Executed (strict : Bool) (r : Realm) (h : Handlers) (p : Program) (w t : World S) :=
  ∃ i a j, Evaluation p ∧ Setup strict r h w .duration p.receiver i a ∧ Lookup strict r p i a ∧
    Fresh r (.duration (operand p.fields)) a j t ∧ (p.arg.isSome = true → i ≠ j) ∧
    Bound strict "result" (.object j) ∧ t.internal j = some (.duration (operand p.fields)) ∧
    w.extendsHeap t

theorem different {h} (a : Available r h w .duration i p.receiver) (free : w.heap.node j = none) :
    p.arg.isSome = true → i ≠ j := by
  cases p with
  | mk arg b log answer =>
    cases arg with
    | none => intro bad; cases bad
    | some input =>
      change Available r h w .duration i (some ⟨input,[]⟩) at a
      cases a with
      | update _ _ recv =>
        intro _ eq
        rw [← eq,recv.1] at free
        cases free

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r} {w : World S}, Live r p.site w →
    ∀ h, ∃ t, Executed strict r h p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have ev := evaluated ok
  intro S r w live h
  obtain ⟨i,a,init,recv,wa⟩ := prepare strict r h w ev.start
  obtain ⟨j,t,alloc,state⟩ :=
    a.created r.prototype (v := .duration (operand p.fields)) ev.input.valid
  exact ⟨t,i,a,j,ev,init,lookup strict (live.preserved wa) recv,
    ⟨alloc,state⟩,different (p := p) recv state.2.1,bound _ _ _,state.2.2.2.1,
    World.append wa state.2.2.2.2.2.2⟩

theorem realized {strict} (h : Verified strict p) (handlers : Handlers) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executed strict r handlers p w t := by
  obtain ⟨r,_,w,global⟩ := TemporalTypes.possible p.site
  obtain ⟨t,run⟩ := h global.site handlers
  exact ⟨r,w,t,global.site,run⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∀ h, ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executed strict r h p w t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have pass : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,pass,realized pass⟩

end JsProof.Test262.TemporalDurationEvents

import Test262TemporalStyleCheckSyntax

/-!
Resolve toLocaleString through the prototype, prepare fresh options, check the brand, and follow the formatter or allocate a TypeError. Constructor identity is checked through the fresh error's prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStyleCheck
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm text)
open TemporalTypes (Available TypeErrorInfo)
open TemporalIntlCalendar (ErrorReady)
open TemporalLocaleFormat (Bag KeyPart LocaleArg Call Live Prepare componentValue)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalStringPrecision (Saved Bound bound)
open TemporalLex (Reader take word string)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Part Style)

variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {v : Payload}
  {f : Family} {c : Calendar} {env : Host} {i j a : ObjectId} {strict : Bool}
  {xs : List Probe} {p : Probe} {parts : List Part} {pairs : Bool} {vs : List V}
  {styles : List Choice} {n pos : Nat}


structure Ready (r : Realm) (e : TypeErrorInfo) (f : Family) (w : World S) : Prop where
  call : Live r f w
  errors : ErrorReady r e w

theorem Ready.keep (h : Ready r e f w) (ext : w.extendsHeap t) : Ready r e f t :=
  ⟨h.call.keep ext,TemporalBrand.keeps ext h.errors.1,h.errors.2⟩

structure Failed (r : Realm) (e : TypeErrorInfo) (v : Payload) (i : ObjectId)
    (w : World S) (a : Call) (t : World S) : Prop where
  method : ∀ op, Get op w.heap i (key "toLocaleString") (.object i) 2 (.normal (.object r.fn),w.heap)
  callable : r.calls r.fn = true
  abrupt : ∃ args u, Prepare r w a.locale a.bag args u ∧
    (∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
      enter u.slots (.require v.family) (.object i) args u.heap k = k i args u.heap) ∧
    u.internal i = some v ∧ LocaleFormat.conflict v.family a.bag.options = true ∧
    a.request v.family = none ∧ TemporalTypes.Caught r e u t .type

def ResultOf (strict : Bool) (env : Host) (r : Realm) (e : TypeErrorInfo) (v : Payload)
    (c : Calendar) (i : ObjectId) (w : World S) (p : Probe) (t : World S) : Prop :=
  if p.throws then Failed r e v i w p.call t else
    TemporalLocaleFormat.Applied strict env r v i c .typed w p.call t

theorem perform (strict : Bool) (env : Host) (ready : Ready r e v.family w)
    (stored : Saved r w v i) (ok : p.ok v c = true) :
    ∃ t, ResultOf strict env r e v c i w p t ∧ w.extendsHeap t := by
  unfold Probe.ok at ok
  unfold ResultOf
  cases h : p.throws with
  | false =>
    rw [h] at ok
    exact TemporalLocaleFormat.call strict env ready.call stored ok
  | true =>
    rw [h] at ok
    have no : p.call.request v.family = none := by
      simpa only [ite_true,Option.isNone_iff_eq_none] using ok
    obtain ⟨args,u,prep,ext⟩ := TemporalLocaleFormat.prepare ready.call p.call.locale p.call.bag
    obtain ⟨t,raised,later⟩ := TemporalIntlCalendar.caught (ready.keep ext).errors
    obtain ⟨_,_,_,_,node⟩ := stored.ready
    obtain ⟨_,proto,field⟩ := ready.call.method
    have kept := stored.keep ext
    refine ⟨t,?_,World.append ext later⟩
    exact ⟨fun _ => ⟨_,Search.parent node rfl rfl (.own proto field),Objects.Read.data⟩,
      ready.call.callable,⟨args,u,prep,fun _ k => accepted kept.ready.branded args _ k,
        kept.content,(LocaleFormat.incompatible ..).mp no,no,raised⟩⟩

inductive Calls (strict : Bool) (env : Host) (r : Realm) (e : TypeErrorInfo) (v : Payload)
    (c : Calendar) (i : ObjectId) : World S → List Probe → World S → Prop where
  | done {first} : Calls strict env r e v c i first [] first
  | more {first item middle ps last} : ResultOf strict env r e v c i first item middle →
      Calls strict env r e v c i middle ps last → Calls strict env r e v c i first (item::ps) last

theorem calls (strict : Bool) (env : Host) (ready : Ready r e v.family w)
    (stored : Saved r w v i) (ok : xs.all (Probe.ok v c) = true) :
    ∃ t, Calls strict env r e v c i w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,step,ext⟩ := perform strict env ready stored ok.1
    obtain ⟨t,rest,later⟩ := ih (ready.keep ext) (stored.keep ext) ok.2
    exact ⟨t,.more step rest,World.append ext later⟩

end JsProof.Test262.TemporalStyleCheck

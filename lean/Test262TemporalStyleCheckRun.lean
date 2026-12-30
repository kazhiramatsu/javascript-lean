import Test262TemporalStyleCheckLoop

/-!
The same table and receiver survive successive caught exceptions. The theorem quantifies over host format parts and over every initial heap with the ordinary methods and error prototype installed. The concrete realm discharges the initial conditions.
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


def Body (strict : Bool) (env : Host) (r : Realm) (e : TypeErrorInfo) (v : Payload) (c : Calendar)
    (i a : ObjectId) (vs : List V) (w t : World S) : Start → Prop
  | .single _ => t = w
  | .loop pairs parts _ styles =>
    Loop strict env r e v c i pairs styles a vs.length w 0 parts vs t

theorem body {s : Start} (strict : Bool) (env : Host) (ready : Ready r e v.family w)
    (stored : Saved r w v i) (seen : Seen w a vs s) (ok : s.ok v c = true) :
    ∃ t, Body strict env r e v c i a vs w t s ∧ w.extendsHeap t := by
  cases s with
  | single => exact ⟨w,rfl,World.unchanged w⟩
  | loop =>
    exact loop strict env ready stored seen.1 seen.2
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2

def Resolve (strict : Bool) (env : Host) (c : Calendar) :=
  env.available.has (c.id env) = true ∧
  ∀ loc, c = Calendar.resolved loc → Bound strict "calendar" (text (env.localeCalendar loc))

theorem resolve (strict : Bool) (env : Host) (c : Calendar) : Resolve strict env c := by
  refine ⟨LocaleFormat.selected env c,?_⟩
  exact fun _ _ => bound _ _ _

structure Executed (strict : Bool) (env : Host) (r : Realm) (e : TypeErrorInfo)
    (p : Program) (w t : World S) (v : Payload) (i : ObjectId) : Prop where
  data : p.input.Valid v
  trace : ∃ a vs b m u,
    Prepared r strict w a vs b p.start ∧ Resolve strict env p.calendar ∧
    TemporalBuiltin.Resolved strict b.heap r.root r.ctor (.ctor p.input.family.name) ∧
    r.calls r.ctor = true ∧ b.create r.prototype v = some (i,m) ∧
    b.Created r.prototype v i m ∧ Bound strict p.id (.object i) ∧
    Calls strict env r e v p.calendar i m p.start.initial u ∧
    Body strict env r e v p.calendar i a vs u t p.start
  receiver : Saved r t v i
  preserved : w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r e} {w : World S} (env : Host), Ready r e p.input.family w →
    ∃ v i t, Executed strict env r e p w t v i

theorem verified {p : Program} (proof : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e w env ready
  unfold check at proof
  cases evaluated : p.input.evaluate with
  | none => rw [evaluated] at proof; cases proof
  | some v =>
    rw [evaluated] at proof
    have ok : p.start.ok v p.calendar = true := proof
    have data := TemporalConstruct.valid evaluated
    obtain ⟨a,vs,b,arr,seen,ext⟩ := prepare strict r w ok
    have first := ready.keep ext
    obtain ⟨i,m,made,fresh⟩ := World.created b r.prototype data.2.2.2
    have grow := fresh.2.2.2.2.2.2
    have stored : Saved r m v i :=
      ⟨⟨v,fresh.2.2.2.1,rfl,fresh.1,fresh.2.2.1⟩,fresh.2.2.2.1⟩
    have valid := first.keep grow
    rw [← data.2.2.1] at valid
    obtain ⟨u,init,move⟩ := calls strict env valid stored (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨t,rest,last⟩ := body strict env (valid.keep move) (stored.keep move)
      (seen.keep (World.append grow move)) ok
    have later := World.append move last
    exact ⟨v,i,t,data,⟨a,vs,b,m,u,arr,resolve ..,TemporalBuiltin.resolved strict (.ctor first.call.first),
      first.call.ctor,made,fresh,bound _ _ _,init,rest⟩,stored.keep later,
      World.append ext (World.append grow later)⟩

open TemporalBuiltin.Example (box owner)

def world (f : Family) : World Unit :=
  ⟨⟨[box f.name 3,{},{},owner 4,box "toLocaleString" 5,{},box "constructor" 7,{},
    box "constructor" 9,{}],()⟩,fun _ => none,0⟩

def realm : Realm := ⟨⟨0,1,2,3,fun _ => 4,5,fun i => [3,5,7,9].contains i⟩,6,7⟩

theorem ready (f : Family) : Ready realm ⟨8,9⟩ f (world f) :=
  ⟨⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨_,rfl,rfl⟩,⟨_,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,⟨{},rfl,rfl,fun _ => rfl⟩⟩,⟨_,rfl,Object.own_put _ _ _⟩,by decide⟩

def Witness (strict : Bool) (p : Program) :=
  ∃ v i t, Executed strict TemporalLocaleFormat.witnessHost realm ⟨8,9⟩ p (world p.input.family) t v i

theorem realized {p : Program} (h : Verified strict p) : Witness strict p :=
  h _ (ready _)

end JsProof.Test262.TemporalStyleCheck

import Test262TemporalLocaleFormatCall

/-!
A resolved calendar requires the formatter to be created first.
Keep this ordering distinct from the ordinary case. The theorem holds
for every host in the model. The sample partition only witnesses
inhabitation and never determines the expected output.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {p : Program}
  {i j : ObjectId} {v : Payload} {b : Bag} {c : Calendar} {q : Request} {a : Call}
  {x : Text} {e : Expected} {strict : Bool}

def before (p : Program) : Expected :=
  match p.calendar with
  | .resolved _ => p.expected
  | _ => .typed

def after (p : Program) : Expected :=
  match p.calendar with
  | .resolved _ => .typed
  | _ => p.expected

def CalendarBinding (env : Host) (strict : Bool) (p : Program) :=
  match p.calendar with
  | .resolved loc =>
    p.input.args.length = 2 ∧ (p.input.family = Family.monthDay ∨ p.input.family = Family.yearMonth) ∧
    Bound strict "calendar" (text (env.localeCalendar loc)) ∧
    ∃ a : Formatter, p.expected = Expected.reference a ∧ a.locale.language = loc
  | _ => True

theorem calendar_binding (env : Host) (strict : Bool) (shape : validBinding p = true) :
    CalendarBinding env strict p := by
  obtain ⟨_,scope⟩ := Bool.and_eq_true_iff.mp shape
  unfold CalendarBinding
  cases cal : p.calendar with
  | resolved loc =>
    rw [cal] at scope
    obtain ⟨both,formatter⟩ := Bool.and_eq_true_iff.mp scope
    obtain ⟨pos,partialDate⟩ := of_decide_eq_true both
    cases e : p.expected with
    | typed => rw [e] at formatter; cases formatter
    | reference a =>
      rw [e] at formatter
      exact ⟨pos,partialDate,TemporalStringPrecision.bound _ _ _,a,rfl,of_decide_eq_true formatter⟩
  | _ => exact True.intro

structure Executed (strict : Bool) (env : Host) (r : Realm) (p : Program)
    (v : Payload) (i : ObjectId) (w b m a t : World S) : Prop where
  earlier : Reference r (before p) w b
  shape : validBinding p = true
  resolved : CalendarBinding env strict p
  present : env.available.has (p.calendar.id env) = true
  fields : p.input.Valid v
  ctor : TemporalBuiltin.Resolved strict b.heap r.root r.ctor (.ctor p.input.family.name)
  callable : r.calls r.ctor = true
  created : b.create r.prototype v = some (i,m)
  fresh : b.Created r.prototype v i m
  bound : Bind strict p i
  later : Reference r (after p) m a
  steps : Run strict env r v i p.calendar p.expected a p.calls t
  receiver : Saved r t v i
  preserved : w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r} {w : World S} (env : Host), Live r p.input.family w →
    ∃ v i b m a t, Executed strict env r p v i w b m a t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r w env ready
  obtain ⟨shape,body⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,first,ext⟩ := reference ready (before p)
  have valid := ready.keep ext
  cases result : p.input.evaluate with
  | none => rw [result] at body; cases body
  | some v =>
    rw [result] at body
    have args := TemporalConstruct.valid result
    obtain ⟨i,m,made,fresh⟩ := World.created b r.prototype args.2.2.2
    have grow := fresh.2.2.2.2.2.2
    have saved : Saved r m v i :=
      ⟨⟨v,fresh.2.2.2.1,rfl,fresh.1,fresh.2.2.1⟩,fresh.2.2.2.1⟩
    obtain ⟨a,other,allocated⟩ := reference (valid.keep grow) (after p)
    have current := (valid.keep grow).keep allocated
    rw [← args.2.2.1] at current
    obtain ⟨t,steps,kept,final⟩ := run strict env current (saved.keep allocated)
      (c := p.calendar) (e := p.expected) (xs := p.calls) body
    exact ⟨v,i,b,m,a,t,first,shape,calendar_binding env strict shape,LocaleFormat.selected env _,
      args,TemporalBuiltin.resolved strict (.ctor valid.first),valid.ctor,made,fresh,bind strict p i,
      other,steps,kept,World.append ext (World.append grow (World.append allocated final))⟩

def witnessHost : Host where
  localeCalendar _ := ascii "gregory"
  available := CalendarId.all
  selected _ := by decide
  gregorian := rfl
  parts _ _ := [ascii "sample"]
  durationParts _ _ := [ascii "sample"]

def Witness (strict : Bool) (p : Program) :=
  ∃ v i b m a t, Executed strict witnessHost TemporalInvalid.Example.realm p v i (world p.input.family) b m a t

theorem realized (h : Verified strict p) : Witness strict p :=
  h witnessHost (live _)

end JsProof.Test262.TemporalLocaleFormat

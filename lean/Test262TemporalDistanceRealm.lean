import Test262TemporalMoveExecution
import Test262TemporalOptionsTrace
import Test262TemporalHelpers
import ObjectTemporalCivilDifference

/-!
Each calendar receiver inherits two distinct difference methods.
Allocation of the argument copy and result preserves these lookups.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistance
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Store State seek storedDate Scope)
open Options (Measure)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalBuiltin (ValueSlot)

def method (since : Bool) : String := if since then "since" else "until"

structure Host extends prior : TemporalBoundary.Host where
  untilId : ObjectId
  sinceId : ObjectId

def Host.member (r : Host) (since : Bool) := if since then r.sinceId else r.untilId

structure Live (r : Host) (p : Params) (w : World S) : Prop where
  before : TemporalBoundary.Live r.prior p w
  clean : TemporalOptions.Clean r.base w
  operation : ∀ since, ValueSlot w.heap (r.prototype p.kind.family) (method since) (r.member since) ∧
    r.calls (r.member since) = true

variable {S : Type} {w t : World S} {r : Host} {p : Params}

theorem Live.keep (h : Live r p w) (ex : w.extendsHeap t) : Live r p t :=
  ⟨h.before.keep ex,h.clean.preserved ex,
    fun sub => ⟨TemporalBrand.keeps ex (h.operation sub).1,(h.operation sub).2⟩⟩

theorem Live.resolved (h : Live r p w) (strict since : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root (r.member since)
      (.method p.kind.family.name true (method since)) :=
  TemporalBuiltin.resolved strict (.member h.before.fields.live.global.site.first
    h.before.fields.live.global.site.second (h.operation since).1)

namespace Example
open TemporalInvalid.Example (box)
open TemporalMerge.Example (ctor)

def realm : Host :=
  ⟨⟨⟨⟨⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 9 ||
    i == 10 || i == 11 || i == 12 || i == 13 || i == 15 || i == 16 || i == 17 || i == 18 || i == 20 ||
    i == 21 || i == 22 || i == 23 || i == 24 || i == 25⟩,
    6,7⟩,⟨8,9⟩,10⟩,11,12⟩,13,14,15,16,17,18,19,20⟩,21,22⟩

def prototype :=
  let p := (TemporalBoundary.Example.prototype.put (key "until") (.data (.object 21) true false true)).put
    (key "since") (.data (.object 22) true false true)
  let m := p.put (key "withCalendar") (.data (.object 23) true false true)
  (m.put (key "year") (TemporalGetter.field 24)).put (key "monthCode") (TemporalGetter.field 25)

def root (p : Params) :=
  (box "Duration" 13).put (key p.kind.family.name) (.data (.object 3) true false true)

def arrayProto : Object :=
  ({prototype := some 1} : Object).put (.symbol 2) (.data (.object 18) true false true)

def world (p : Params) : World Unit :=
  ⟨⟨[root p,{},arrayProto,ctor,prototype,{},box "constructor" 7,{},box "constructor" 9,{},{},{},{},
      TemporalBuiltin.Example.owner 14,box "negated" 15,{},{},{},{},box "next" 20,{},{},{},{},{},{}],()⟩,fun _ => none,0⟩

theorem live (p : Params) : Live realm p (world p) := by
  refine ⟨?_,⟨{},rfl,rfl,fun _ => rfl⟩,fun since => ?_⟩
  case refine_2 => cases since <;> exact ⟨⟨prototype,rfl,rfl⟩,rfl⟩
  refine ⟨⟨⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨⟨?_,?_,?_,rfl,?_⟩,?_,by decide⟩,?_,rfl⟩,
    ⟨⟨prototype,rfl,rfl⟩,rfl⟩,⟨⟨prototype,rfl,rfl⟩,rfl⟩⟩,?_,?_,?_,?_,⟨rfl,rfl⟩,?_⟩
  · exact ⟨root p,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,rfl⟩
  · exact ⟨prototype,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,Object.own_put _ _ _⟩
  · refine ⟨root p,rfl,?_⟩
    obtain ⟨s,k⟩ := p
    cases k <;> rfl
  · exact ⟨TemporalBuiltin.Example.owner 14,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · change (14 : Nat) ≠ 4
    decide
  · intro sub
    cases sub <;> exact ⟨⟨prototype,rfl,rfl⟩,rfl⟩

end Example

end JsProof.Test262.TemporalDistance

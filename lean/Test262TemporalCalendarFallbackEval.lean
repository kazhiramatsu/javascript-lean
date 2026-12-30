import Test262TemporalCalendarFallbackRead
import Test262TemporalCalendarFallbackRealm

/-!
Resolve from twice in the extended heap. The diagnostic messages cannot
supply evidence for the failure reason. Require a parsed annotation and
a lookup failure in the very same host as for the object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarFallback
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Caught)

variable {S : Type} {r : Realm} {p : Program} {w : World S}

inductive Annotation (strict : Bool) (env : CalendarId.Host) (p : Program)
    (r : Realm) (w t : World S) : Prop where
  | unavailable {q : TemporalAlias.Reading} :
    TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target →
    r.calls r.fn = true →
    TemporalAlias.Parsed p.kind p.annotated q → q.raw = p.name →
    env.has (q.raw.map ISO.lowerASCII) = false → Caught r w t →
    Annotation strict env p r w t

structure Run (strict : Bool) (env : CalendarId.Host) (p : Program) (r : Realm)
    (w t : World S) : Prop where
  temporal : acceptsCalendar p.kind = true
  method : p.site.target.Listed
  order : ∃ u, Attempt strict env p r w u ∧ Annotation strict env p r u t
  kept : w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  unavailable draft p.name = true ∧ CalendarId.Accepts deployed true p.name ∧
    ∀ (env : CalendarId.Host), unavailable env p.name = true →
      ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w →
        ∃ t, Run strict env p r w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨kind,adm⟩,good⟩,read⟩ := ok
  cases h : TemporalAlias.readString p.kind p.annotated with
  | none => rw [h] at read; cases read
  | some q =>
    rw [h] at read
    have same : q.raw = p.name := of_decide_eq_true read
    obtain ⟨missing,other⟩ := different good
    refine ⟨missing,other,?_⟩
    intro env absent S r w live
    have bad := rejects good absent
    obtain ⟨u,first,pres⟩ := attempt strict live bad
    have again := live.preserved pres
    obtain ⟨t,raised,kept⟩ := TemporalInvalid.caught again
    refine ⟨t,kind,TemporalBuiltin.listed adm,⟨u,first,.unavailable
      (again.resolved strict) again.callable (TemporalAlias.parsed h) same ?_ raised⟩,
      World.append pres kept⟩
    rw [same]
    exact bad.missing

theorem realized {strict : Bool} (ok : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Run strict draft p r w t := by
  have live := TemporalInvalid.Example.live p.site
  obtain ⟨t,run⟩ := ok.2.2 draft ok.1 Unit _ _ live
  exact ⟨_,_,t,live,run⟩

end JsProof.Test262.TemporalCalendarFallback

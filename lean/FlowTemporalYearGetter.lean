import FlowTemporalYearRead

/-!
Calendar observations are determined by the receiver's payload.
For an object returned by the factory, an actual plan trace is equivalent
to the full getter contract with arbitrary implementation callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

def actual (r : TemporalYear.Realm) (p : TemporalYear.Program)
    (y i : Nat) : Code S CalendarYear.Answer :=
  let a := Series.read p.calendar y p.property
  seq (get r i (key p.property.name) (value a))
    (seq (enterDate p i (value a)) (.done a))

theorem projection (made : Construct strict r p y w i t) (seen : ReadResult r p t i a) :
    a = Series.read p.calendar y p.property := by
  obtain ⟨v,slot,_,answers⟩ := seen.2.2
  obtain ⟨_,_,_,_,_,created⟩ := made.allocation
  have same := Option.some.inj (slot.symm.trans created.2.2.2.1)
  subst v
  exact (made.first.getter _ _).mp ((answers a).mpr rfl)

theorem actual_iff (made : Construct strict r p y w i t) :
    Trace (actual r p y i) t a u ↔ ReadResult r p t i a ∧ t = u := by
  rw [trace_iff,actual,seq_iff]
  constructor
  · rintro ⟨_,start,tail⟩
    obtain ⟨read,rfl⟩ := get_iff.mp start
    obtain ⟨_,brand,finish⟩ := seq_iff.mp tail
    obtain ⟨enter,rfl⟩ := enterDate_iff.mp brand
    cases finish
    obtain ⟨_,_,_,_,_,created⟩ := made.allocation
    exact ⟨⟨read,enter,_,created.2.2.2.1,made.first.kind,made.first.getter _⟩,rfl⟩
  · rintro ⟨read,rfl⟩
    have answer := projection made read
    subst a
    exact ⟨_,get_iff.mpr ⟨read.1,rfl⟩,seq_iff.mpr ⟨_,enterDate_iff.mpr ⟨read.2.1,rfl⟩,.done⟩⟩

theorem independent (made : Construct strict r p y w i t)
    (left : Trace (actual r p y i) t a u) (right : ReadResult r p t i b) :
    a = b ∧ t = u := by
  obtain ⟨seen,eq⟩ := (actual_iff made).mp left
  exact ⟨(projection made seen).trans (projection made right).symm,eq⟩

end JsProof.Test262.TemporalYearComposition

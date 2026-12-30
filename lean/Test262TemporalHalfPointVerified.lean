import Test262TemporalHalfPointRead

/-!
The certificate has both a universal quantifier over compatible heaps
and an explicit initial heap admitting the complete execution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
variable {S : Type} {w t v z : World S} {i j k l fn g : ObjectId} {r : Realm}
  {a b : Point} {q : Nat} {u : Measure} {d : Duration} {strict since : Bool}
open TemporalShiftSeries (Host Api)
variable {h : Host} {f : Family} {x : Trial} {ref : Reference}

def shape (p : Program) :=
  domain p.family && (site p.family false).target.admitted &&
    (site p.family p.since).target.admitted && totalSite.target.admitted &&
    p.steps.any Instruction.tests

def check (p : Program) := shape p && verifies p.family p.since [] p.steps

structure Verified (strict : Bool) (p : Program) : Prop where
  unrounded : (site p.family false).target.Listed
  rounded : (site p.family p.since).target.Listed
  total : totalSite.target.Listed
  compared : p.steps.any Instruction.tests = true
  universal : ∀ (S : Type) (h : Host) fn g (w : World S), Home h p.family fn g w →
    ∃ z, Runs strict h p.family p.since fn g [] p.steps w z ∧ w.extendsHeap z
  witness : ∃ h fn g, ∃ w z : World Unit, Home h p.family fn g w ∧
    Runs strict h p.family p.since fn g [] p.steps w z ∧ w.extendsHeap z

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,shape,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨dom,first⟩,method⟩,last⟩,test⟩,rest⟩ := ok
  have good : p.family ≠ .duration := by
    intro bad
    rw [bad] at dom
    cases dom
  have home := here p.family good
  obtain ⟨z,did,ext⟩ := runs strict dom home .nil rest
  exact ⟨TemporalBuiltin.listed first,TemporalBuiltin.listed method,
    TemporalBuiltin.listed last,test,fun _ _ _ _ _ h => runs strict dom h .nil rest,
    _,_,_,_,_,home,did,ext⟩

end JsProof.Test262.TemporalHalfPoint

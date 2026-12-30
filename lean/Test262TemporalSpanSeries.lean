import Test262TemporalSpanSeriesParse

/-!
A certified script verifies in every compatible pristine realm, with a
concrete realization and a complete trace of heap extensions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)
open TemporalShiftSeries (Host Api)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)

abbrev Tokens := TemporalLex.Tokens

def check (p : Program) :=
  p.context.site.target.admitted && p.steps.any Instruction.tests && verifies p.context [] p.steps

def Verified (strict : Bool) (p : Program) :=
  p.context.site.target.Listed ∧ p.steps.any Instruction.tests = true ∧
    ∀ (S : Type) (m : Host) fn (w : World S), Home m fn p.context w →
      ∃ z, Runs strict p.context m fn [] p.steps w z ∧ w.extendsHeap z

theorem verified {p : Program} (ok : check p = true) (strict : Bool) :
    Verified strict p := by
  simp only [check,Bool.and_eq_true] at ok
  exact ⟨TemporalBuiltin.listed ok.1.1,ok.1.2,fun _ _ _ _ h => runs strict h .nil ok.2⟩

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ m fn, ∃ w z : World Unit, Home m fn p.context w ∧
      Runs strict p.context m fn [] p.steps w z ∧ w.extendsHeap z

theorem prove {src header body : String} {ts : TemporalLex.Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  have exampleHome := here p.context
  obtain ⟨z,run,ext⟩ := proof.2.2 _ _ _ _ exampleHome
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,proof,_,_,_,_,exampleHome,run,ext⟩

end JsProof.Test262.TemporalSpanSeries

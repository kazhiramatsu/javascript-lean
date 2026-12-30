import ObjectIntlNumberUnitAccess
import ObjectIntlLanguageEntry

/-!
Project constructor completion after the allocation and unit-option stage. The prototype of the fresh RangeError is supplied by the invocation realm. TypeError has its own abrupt form in the object model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberUnit
open Values (Text)

def finish (proto receiver : ObjectId) (h : Store) : Verdict → Outcome Unit Value
  | .ready => (.normal (.object receiver),h)
  | .noCurrency | .noUnit => (.typeError,h)
  | .malformedCurrency | .malformedUnit => LocaleEntry.range proto h

inductive Completes (x : Input) (proto receiver : ObjectId) (h : Store) :
    Verdict → Outcome Unit Value → Prop where
  | success : Projected x → Completes x proto receiver h .ready (.normal (.object receiver),h)
  | type : (r = .noCurrency ∨ r = .noUnit) → Completes x proto receiver h r (.typeError,h)
  | range : (r = .malformedCurrency ∨ r = .malformedUnit) →
      h.node h.nodes.length = none → out.node h.nodes.length = some {prototype:=some proto} →
      Completes x proto receiver h r (.throwValue (.object h.nodes.length),out)

theorem completes {x r} (ok : Checked x r) (p i h) : Completes x p i h r (finish p i h r) := by
  cases r with
  | ready => exact .success (ok.observe rfl)
  | noCurrency => exact .type (.inl rfl)
  | noUnit => exact .type (.inr rfl)
  | malformedCurrency | malformedUnit =>
    apply Completes.range _ (Heap.allocate_fresh h {prototype:=some p}) (Heap.node_allocate ..)
    decide

structure Executed (x : Input) (r : Verdict) : Prop where
  input : Checked x r
  result : ∀ p i h, Completes x p i h r (finish p i h r)

theorem Checked.executes {x r} (ok : Checked x r) : Executed x r := ⟨ok,completes ok⟩

def matchesVerdict (x : Input) (r : Verdict) := eligible x && decide (run x = r)

theorem executes {x r} (ok : matchesVerdict x r = true) : Executed x r := by
  rw [matchesVerdict,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (checked ok.1 ok.2).executes

theorem noLater (unit : Text) :
    run ⟨.money,none,some unit⟩ = .noCurrency ∧
    (run ⟨.money,none,some unit⟩).reads = ["style","currency"] := ⟨rfl,rfl⟩

theorem earlier {cash : Text} (bad : ¬Currency cash) :
    run ⟨.measure,some cash,none⟩ = .malformedCurrency := by
  have no := Bool.eq_false_iff.mpr (fun yes => bad (currency_iff.mp yes))
  have early : international ⟨.measure,some cash,none⟩ = .malformedCurrency := by
    rw [international]
    dsimp only
    rw [no]
    rfl
  rw [run,early]
  rfl

end JsProof.Objects.Intl.NumberUnit

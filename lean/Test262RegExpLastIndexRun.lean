import Test262PermanentDataRecord
import Test262RegExpBirthRun
import NumberPrecision

/-! A fresh literal or freshly constructed RegExp carries a positive
zero lastIndex. The standard helper tries one, restores the old
value and observes the failed deletion. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 5500
namespace JsProof.Test262.RegExpLastIndex
open Objects
open RegExpBirth (Binding Frame Flagged flags flagged)
open RegExpExec (lastKey)
open Values (Datum Number)

structure Program where
  binding : Binding
  value : Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def old := Objects.Value.primitive (.number .posZero)
def trial := Objects.Value.primitive (.number (.ofNat (0 + 1)))

theorem probe_number :
    (Number.ofNat (0+1)).finiteUnits = some (false,(0+1)*2^1074) ∧ old ≠ trial := by
  exact ⟨Number.natural_exact (by decide),by decide⟩

def check (p : Program) :=
  (flags p.binding []).isSome && Harness.same p.value (.number .posZero) &&
    p.writable && !p.enumerable && !p.configurable

def Valid (p : Program) (v : Frame) :=
  Flagged p.binding [] v ∧
    (RegExpBirth.lookup p.binding.name v.id).Read v.realm.heap ∧
    p.value = .number .posZero ∧ p.writable = true ∧ p.enumerable = false ∧ p.configurable = false ∧
    StringFlags.literal.own lastKey =
      some (.data (.primitive p.value) p.writable p.enumerable p.configurable) ∧
    ∀ call, PermanentData.Observed call v.realm.heap v.id StringFlags.literal lastKey old trial 0

def Verified (p : Program) := ∃ v, Valid p v

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : flags p.binding [] with
  | none => rw [hit] at ok;cases ok
  | some v =>
    obtain ⟨left,nc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,ne⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨left,w⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨_,sv⟩ := Bool.and_eq_true_iff.mp left
    have zero := (Harness.same_iff _ _).mp sv
    have e : p.enumerable = false := by rw [Bool.not_eq_true'] at ne;exact ne
    have c : p.configurable = false := by rw [Bool.not_eq_true'] at nc;exact nc
    have bound := flagged hit
    obtain ⟨_,_,entry,_⟩ := bound
    obtain ⟨_,_,_,place⟩ := entry.evaluation
    obtain ⟨o,next,_,slot,assign,_,node,_,_⟩ := place false
    simp only [GlobalVar.env,TopLevel.Env.assign,TopLevel.find,slot,TopLevel.varProperty] at assign
    cases assign
    have own : StringFlags.literal.own lastKey = some (PermanentData.descriptor old) := rfl
    refine ⟨v,flagged hit,?_,zero,w,e,c,?_,fun call =>
      PermanentData.observed call entry.target own probe_number.2 0⟩
    · exact ⟨_,.own node (Object.own_put ..),.data⟩
    · rw [zero,w,e,c]
      exact own

end JsProof.Test262.RegExpLastIndex

import Test262StringReplaceMathMatch
import Test262StringReplaceMathShift

/-! GetSubstitution consumes two template units per numeric reference.
It visits only the remaining template, never the inserted capture.
The sole successful match leaves no prefix or suffix of the subject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceMath
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open Strings.Build (copies copies_length copies_valid)
open Objects.Compound.Power (Engine ExactAt Inputs)

open RegExpReplace
open RegExpExec (Ops)

variable {S : Type}

theorem numbered (s : Text) (n : Nat) :
    pick s (entire s) none 36 (49 :: copies [36,49] n) =
      (.fixed s,copies [36,49] n) := by
  cases n <;> rfl

theorem expanded_all (ops : Ops S) (h : Heap S) (s : Text) (n : Nat) :
    Expands ops s (entire s) none (copies [36,49] n) h (.normal (copies s n),h) := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    exact .step (numbered s n) (show Evaluated ops h (.fixed s) (.normal s,h) from rfl) ih

theorem replaced (ops : Ops S) (box : Boxer S) (h : Heap S) (s : Text) (n : Nat) :
    Replaced ops box s (entire s) h (.template (copies [36,49] n)) (.normal (copies s n),h) :=
  replacement_iff.mp (substitute_iff.mpr (expanded_all ops h s n))

theorem inserted (s out : Text) :
    ((Current.mk 0 []).insert s (entire s) out).result s = out := by
  change (out ++ s.drop (0+s.length)) = _
  rw [Nat.zero_add,List.drop_length,List.append_nil]

def output := copies subject (2^15)

theorem exact_length : output.length = 34359738368 := by
  rw [output,copies_length,subject_ready.2.1]

theorem legal_length : Text.Representable output :=
  ⟨copies_valid subject_ready.2.2.1.1 _,Nat.le_trans (Nat.le_of_eq exact_length) (by decide)⟩

theorem replacement_value (ops : Ops S) (box : Boxer S) (h : Heap S) :
    Replaced ops box subject (material (hit (2^20))) h (.template template) (.normal output,h) ∧
    ((Current.mk 0 []).insert subject (material (hit (2^20))) output).result subject = output := by
  rw [(result (2^20)).2]
  exact ⟨replaced ops box h subject (2^15),inserted subject output⟩

end JsProof.Test262.StringReplaceMath

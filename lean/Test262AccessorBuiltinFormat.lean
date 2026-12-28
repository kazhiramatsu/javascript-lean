import Test262NumberFormatGate
import Test262Decimal
import Test262CompoundArithmetic
import ObjectStringPosition
import ObjectInvoke

/-!
The fractional literal is certified against roundTiesToEven for the exact ratio 11/10. Each cached decimal spelling is checked by the actual NumberFormat pipeline including receiver validation and digit rounding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorBuiltin
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)
open Values (Number)

open NumberFormat (Argument Method)

def fractional : Number := .signed false ⟨0x3ff199999999999a,by decide⟩

theorem literal : Decimal.ofParts false 11 (-1) = some fractional := by decide +kernel

theorem rounded : Decimal.Rounded false 11 10 fractional :=
  ((Decimal.ofParts_iff ..).mp literal).2.2

def argument (fixed : Bool) : Argument :=
  if fixed then .supplied (some (.ok (.ofNat 5))) else .omitted

def method (fixed : Bool) : Method := if fixed then .toFixed else .toString

def digits (n : Number) (fixed : Bool) : Option Text := do
  let .ok s ← NumberFormat.invoke (method fixed) (some n) (argument fixed) | none
  pure s

theorem exact_digits {n fixed s} (ok : digits n fixed = some s) :
    NumberFormat.Executes (method fixed) (some n) (argument fixed) (.ok s) := by
  obtain ⟨result,invoke,ok⟩ := unpack ok
  cases result <;> cases ok
  exact NumberFormat.invoke_iff.mp invoke

theorem one : digits (.ofNat 1) false = some (ascii "1") := by decide +kernel
theorem one_fixed : digits (.ofNat 1) true = some (ascii "1.00000") := by decide +kernel
theorem fractional_fixed : digits fractional true = some (ascii "1.10000") := by decide +kernel

def format (n : Number) (fixed : Bool) : Option Text :=
  if n = .ofNat 1 then some (ascii (if fixed then "1.00000" else "1"))
  else if fixed = true ∧ n = fractional then some (ascii "1.10000")
  else none

theorem formatted {n fixed s} (ok : format n fixed = some s) :
    NumberFormat.Executes (method fixed) (some n) (argument fixed) (.ok s) := by
  apply exact_digits
  rw [format] at ok
  split at ok
  · rename_i eq
    rw [eq]
    cases fixed
    · exact one.trans ok
    · exact one_fixed.trans ok
  · split at ok
    · rename_i both
      obtain ⟨rfl,rfl⟩ := both
      exact fractional_fixed.trans ok
    · cases ok

end JsProof.Test262.AccessorBuiltin

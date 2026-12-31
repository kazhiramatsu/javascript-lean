import Test262IntlTemporalStyle

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalStyle.Tests
open Objects
open Intl.TemporalStyle
open Intl.Options (ascii)
open Intl.DatePlain (Shape)

def good (shape : Shape) : Program := ⟨shape,table shape,flags shape⟩
example (s) : Passed (good s) := by
  apply verified
  rw [verify,decide_eq_true_eq]
  exact ⟨rfl,rfl⟩

def quoted (message : String) : Bool :=
  match lexAll message with
  | .ok [token] => decide (token.lexeme = dynamic false)
  | _ => false

example : quoted "`dateStyle=${dateStyle}: ${field} ${verb} appear`" = true := by kernel_rfl
example : quoted "`dateStyle=${f()}: ${field} ${verb} appear`" = false := by kernel_rfl
example : quoted "`dateStyle=${dateStyle}: ${field} ${verb} appear`;" = false := by kernel_rfl
example : verify {(good .date) with dates:=table .monthDay} = false := by kernel_rfl
example : verify {(good .dateTime) with times:=[]} = false := by kernel_rfl

example : run .time (.date .medium) = .typeError := by kernel_rfl
example : run .yearMonth (.time .short) = .typeError := by kernel_rfl
example : run .dateTime (.time .full) = .normal (ascii "5:06:07 AM") := by kernel_rfl
example : (adjust .dateTime (.time .long)).rematch = true := by kernel_rfl
example : (adjust .dateTime (.time .medium)).rematch = false := by kernel_rfl
example : run .date (.both .full .long) = run .date (.date .full) := restored _ _ _
example : ordered .date [] [.both .full .long] = false := by kernel_rfl
example : ordered .date [.date .full] [.both .full .long] = true := by kernel_rfl

example : counts .dateTime (sequence .dateTime) = ⟨24,0,0,221⟩ := counted _
example : counts .yearMonth (sequence .yearMonth) = ⟨24,4,16,12⟩ := counted _
example : counts .time (sequence .time) = ⟨24,4,16,24⟩ := counted _
end JsProof.Test262.IntlTemporalStyle.Tests

#print axioms JsProof.Test262.IntlTemporalStyle.passBoth
#print axioms JsProof.Test262.IntlTemporalStyle.verified
#print axioms JsProof.Test262.IntlTemporalStyle.supplied
#print axioms JsProof.Test262.IntlTemporalStyle.earlier
#print axioms JsProof.Test262.IntlTemporalStyle.execute
#print axioms JsProof.Test262.IntlTemporalStyle.built
#print axioms JsProof.Objects.Intl.TemporalStyle.slots
#print axioms JsProof.Objects.Intl.TemporalStyle.blocked
#print axioms JsProof.Objects.Intl.TemporalStyle.restored
#print axioms JsProof.Objects.Intl.TemporalStyle.combined

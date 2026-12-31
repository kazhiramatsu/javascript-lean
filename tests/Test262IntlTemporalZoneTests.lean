import Test262IntlTemporalZone

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalZone.Tests
open Objects
open Intl.TemporalZone
open Intl.DatePlain (Shape)
open Intl.Options (ascii)
open Intl.NumberSpan (Item Origin)
open IntlTemporalEra (Form)


def full (m : Form) : Program := ⟨m,(schedule m.range).map (actual m codes)⟩
example (m) : Passed m.parts (full m) := by
  apply verified
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨rfl,rfl⟩

example : verify false (full ⟨true,true⟩) = false := by kernel_rfl
example : verify false ⟨⟨true,false⟩,[]⟩ = false := by kernel_rfl
example : verify false ⟨⟨false,false⟩, (.text (ascii "8/3/2021")) ::
    ((full ⟨false,false⟩).assertions.tail)⟩ = false := by kernel_rfl

def swapped : Expected :=
  .parts ({kind:=ascii "month",value:=ascii "8",origin:=.finish} ::
    (rows codes true ⟨.date,false⟩).tail)
example : verify true ⟨⟨true,true⟩,swapped :: (full ⟨true,true⟩).assertions.tail⟩ = false :=
  by kernel_rfl

def template (r : Bool) (raw : String) : Option Values.Text := do
  let .ok t := lexAll raw | none
  let (s,[]) ← text r t | none
  return s

example : template true "`x${usDateRangeSeparator}y${usDayPeriodSpace}z`" =
    some [120,65537,121,65536,122] := by kernel_rfl
example : template false "`${usDateRangeSeparator}`" = none := by kernel_rfl
example : template false "`${sideEffect()}`" = none := by kernel_rfl
example : periodCondition [Intl.TemporalWall.part .shared "literal" [32]] = none := by kernel_rfl
example : dateCondition [Intl.TemporalWall.part .finish "literal" [42]] = none := by kernel_rfl
example : selectedGaps ⟨[0x202f],[42]⟩ false = ⟨[0x202f],[]⟩ := rfl
example : fill ⟨[0x202f],[42]⟩ [65537,65536] = [42,0x202f] := by kernel_rfl
end JsProof.Test262.IntlTemporalZone.Tests

#print axioms JsProof.Test262.IntlTemporalZone.passBoth
#print axioms JsProof.Test262.IntlTemporalZone.verified
#print axioms JsProof.Test262.IntlTemporalZone.ready
#print axioms JsProof.Test262.IntlTemporalZone.compared
#print axioms JsProof.Test262.IntlTemporalZone.trace

import Test262BufferIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferIndex.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Build

def introScript :=
  "var obj1={valueOf:function(){return 3;}};var obj2={toString:function(){return 8;}};var buffer;"
def part (arg n : String) :=
  "buffer=new SharedArrayBuffer(" ++ arg ++ ");assert.sameValue(buffer.byteLength," ++ n ++ ");"
def parsed (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts
def pass (s : String) := ((parsed (introScript ++ s)).map check).getD false
def unit (x n : String) := pass (part x n)

example : pass (part "obj1" "3" ++ part "obj2" "8") = true := by kernel_rfl
example : unit "obj2" "3" = false := by kernel_rfl
example : unit "obj1" "8" = false := by kernel_rfl
example : pass (part "''" "0" ++ part "'0'" "0" ++ part "'1'" "1") = true := by kernel_rfl
example : pass (part "true" "1" ++ part "false" "0" ++ part "undefined" "0") = true := by kernel_rfl
example : pass (part "NaN" "0" ++ part "null" "0") = true := by kernel_rfl
example : pass (part "0.1" "0" ++ part "0.9" "0" ++ part "1.1" "1") = true := by kernel_rfl
example : pass (part "1.9" "1" ++ part "-0.1" "0" ++ part "-0.99999" "0") = true := by kernel_rfl
example : unit "-1.0" "0" = false := by kernel_rfl
example : unit "1.9" "2" = false := by kernel_rfl
example : unit "0.99999" "1" = false := by kernel_rfl
example : unit "9.9" "9" = true := by kernel_rfl
example : pass (part "obj1" "3" ++ part "obj1" "8" ++ part "obj2" "8") = false := by kernel_rfl
example : fraction true 99999 5 = some (.ofBits 0xbfefffeb074a771d) := by kernel_rfl
example : fraction false 19 1 = some (.ofBits 0x3ffe666666666666) := by kernel_rfl
#guard (parsed (introScript ++ part "0.999990" "0")).isNone
#guard (parsed (introScript ++ part "0.99999x" "0")).isNone
#guard (parsed (introScript ++ part "0.99999n" "0")).isNone
#guard (parsed (introScript ++ part "0.9e1" "9")).isNone
#guard (parsed (introScript ++ part "obj3" "8")).isNone
#guard (parsed (introScript ++ part "'9'" "9")).isNone
#guard (parsed (introScript ++ part "obj1,0" "3")).isNone
#guard (parsed (introScript ++ part "obj1" "3" ++ "alert(1);")).isNone
#guard (parsed ("var obj1={valueOf:function(){return /*\n*/3;}};" ++
    "var obj2={toString:function(){return 8;}};var buffer;" ++ part "obj1" "3")).isNone


end JsProof.Test262.BufferIndex.Tests

#print axioms JsProof.Test262.BufferIndex.subunit
#print axioms JsProof.Test262.BufferIndex.below_minus_one
#print axioms JsProof.Test262.BufferIndex.fraction
#print axioms JsProof.Test262.BufferIndex.exact_decimal
#print axioms JsProof.Test262.BufferIndex.ordered_valueOf
#print axioms JsProof.Test262.BufferIndex.ordered_toString
#print axioms JsProof.Test262.BufferIndex.Program
#print axioms JsProof.Test262.BufferIndex.run
#print axioms JsProof.Test262.BufferIndex.Runs
#print axioms JsProof.Test262.BufferIndex.run_iff
#print axioms JsProof.Test262.BufferIndex.lex
#print axioms JsProof.Test262.BufferIndex.Read.hook
#print axioms JsProof.Test262.BufferIndex.Read.numeric
#print axioms JsProof.Test262.BufferIndex.Read.atom
#print axioms JsProof.Test262.BufferIndex.Read.measure
#print axioms JsProof.Test262.BufferIndex.Read.measures
#print axioms JsProof.Test262.BufferIndex.parse
#print axioms JsProof.Test262.BufferIndex.succeeds
#print axioms JsProof.Test262.BufferIndex.check
#print axioms JsProof.Test262.BufferIndex.Effects
#print axioms JsProof.Test262.BufferIndex.succeeds_iff
#print axioms JsProof.Test262.BufferIndex.check_iff
#print axioms JsProof.Test262.BufferIndex.Pass
#print axioms JsProof.Test262.BufferIndex.pass_both
#print axioms JsProof.Test262.BufferIndex.pass_sloppy
#print axioms JsProof.Test262.BufferIndex.pass_strict
#print axioms JsProof.Test262.BufferIndex.replay
#print axioms JsProof.Test262.BufferIndex.Pass.checked

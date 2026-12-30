import Test262Reflexivity
import Test262IntlDurationTemporal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationTemporal.Checks
open Objects Values

open Intl.Options (ascii)
open Intl.Duration Intl.Duration.Render

def convertedRow : Row := ⟨.string (ascii "P3DT9.500001S"),
  [(.days,3),(.seconds,9),(.milliseconds,500),(.microseconds,1)]⟩
def cal : Row := ⟨.object [2,0,1,3,0,57],[(.years,2),(.weeks,1),(.days,3),(.minutes,57)]⟩
def zero : Row := ⟨.object [],[(.hours,0)]⟩

def compare (parts text : Bool) (rs : List Row) := verify parts ⟨parts,.compare text rs⟩
example : compare false true [convertedRow] = true := by kernel_rfl
example : compare true true [convertedRow] = true := by kernel_rfl
example : compare false true [{convertedRow with fields := [(.days,3),(.seconds,9)]}] = false :=
    by kernel_rfl
example : compare false true [{convertedRow with operand := .string (ascii "P3D9.500001S")}] =
    false := by kernel_rfl
example : compare false false [zero,cal] = true := by kernel_rfl
example : compare true false [cal,zero] = true := by kernel_rfl
example : compare true false [zero,{cal with fields := []}] = false := by kernel_rfl
example : compare false true [cal] = false := by kernel_rfl
example : compare false true [] = false := by kernel_rfl
example : verify true ⟨false,.rewrite [17,1]⟩ = false := by kernel_rfl
example : verify false ⟨false,.rewrite [17,1]⟩ = true := by kernel_rfl
example : verify true ⟨true,.rewrite [2^53+1]⟩ = false := by kernel_rfl
example : Label.stamp {years:=12,minutes:=22,seconds:=9,nanoseconds:=60} =
    ascii "P12YT22M9.00000006S" := by kernel_rfl
example : Label.stamp {} = ascii "PT0S" := by kernel_rfl

def read (s : String) : Option Program :=
  match lexAll s with
  | .ok ts => parse ts
  | .error _ => none

def sample := "var durations=[{string:'PT3M',durationLike:{minutes:3},},];" ++
  "var formatter=new Intl.DurationFormat();" ++
  "for(var {string,durationLike} of durations){" ++
  "var expected=formatter.format(durationLike);var actual=formatter.format(string);"
def label := "assert.sameValue(actual,expected,`\"${string}\"`);}"
example : ((read (sample++label)).map (verify false)) = some true := by kernel_rfl
example : read (sample ++ "assert.sameValue(actual,expected,`\"${object}\"`);}") = none :=
    by kernel_rfl
example : read (sample ++ label ++ "fail();") = none := by kernel_rfl

def helperLoop := "function assertSameParts(actual,expected){" ++
  "assert.sameValue(actual.length,expected.length);for(var i=0;i<actual.length;++i){" ++
  "assert.sameValue(actual[i].type,expected[i].type);" ++
  "assert.sameValue(actual[i].value,expected[i].value);" ++
  "assert.sameValue(actual[i].unit,expected[i].unit);}}"
def compareEnd := "assertSameParts(actual,expected);}"
example : (read (helperLoop ++ sample ++ compareEnd)).map (verify true) = some true := by kernel_rfl
example : (read (helperLoop ++ sample ++ compareEnd)).map callsParts = some false := by kernel_rfl
def rewritten := "var durations=[{string:'PT3M',durationLike:{minutes:3},},];" ++
  "var formatter=new Intl.DurationFormat();" ++
  "for(var {string,durationLike} of durations){" ++
  "var expected=formatter.formatToParts(durationLike);var actual=formatter.formatToParts(string);"
example : read (helperLoop ++ rewritten ++ compareEnd) = none :=
    by kernel_rfl
example : callsParts ⟨true,.rewrite [21]⟩ = true := by kernel_rfl
example : callsParts ⟨false,.rewrite [21]⟩ = false := by kernel_rfl
example : [65] ≠ [66] ∧ Characters.Compared [65] [66] := Characters.blind
example : ¬ Characters.Compared [42] [42,66] := fun h => absurd h.equalLength (by decide)
example : ¬ Characters.Compared [0xd83d,0xde00] [65] := fun h => absurd h.equalLength (by decide)

#print axioms JsProof.Objects.Intl.Duration.Render.Characters.compared_iff
#print axioms JsProof.Objects.Intl.Duration.Render.Characters.blind
#print axioms JsProof.Test262.IntlDurationTemporal.passBoth
#print axioms JsProof.Test262.IntlDurationTemporal.interleaved
#print axioms JsProof.Test262.IntlDurationTemporal.previousEdition
#print axioms JsProof.Objects.Intl.Duration.Render.Rows.allFields
#print axioms JsProof.Objects.Intl.Duration.Render.Label.prints
end JsProof.Test262.IntlDurationTemporal.Checks

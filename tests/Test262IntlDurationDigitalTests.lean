import Test262Reflexivity
import Test262IntlDurationDigital

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationDigital.Checks
open Objects Values

open Intl.Options (ascii)
open Intl.Duration Intl.Duration.Render

def exampleCase (cfg : Config) (xs : Fields) (out : String) : Program :=
  ⟨[("df",cfg)],[⟨"df",xs,ascii out⟩],false⟩

example : verify (exampleCase .autoHours [(.hours,0),(.minutes,-5),(.seconds,-7)] "-05:07") =
    true := by kernel_rfl
example : verify (exampleCase .digital [(.hours,5000),(.seconds,90)] "5,000:00:90") =
    false := by kernel_rfl
example : verify (exampleCase .digital [(.hours,5000),(.seconds,90)] "5000:00:90") =
    true := by kernel_rfl
example : verify (exampleCase .digital [(.days,-7002),(.minutes,-19)] "-7,002 days, 0:19:00") =
    true := by kernel_rfl
example : verify (exampleCase .autoHours [(.days,1),(.minutes,6)] "1 day, 06:00") =
    true := by kernel_rfl
example : verify (exampleCase .unspecified [(.seconds,5),(.nanoseconds,90)] "0:00:05.00000009") =
    true := by kernel_rfl
example : verify (exampleCase (.digits 2) [(.seconds,7),(.milliseconds,129)] "0:00:07.12") =
    true := by kernel_rfl
example : verify (exampleCase (.digits 2) [(.seconds,7),(.milliseconds,129)] "0:00:07.13") =
    false := by kernel_rfl
example : verify (exampleCase (.digits 9) [(.milliseconds,2000056)] "0:00:2000.056000000") =
    true := by kernel_rfl
example : verify ⟨[("df",.digital)],[⟨"dfGhost",[(.minutes,3)],ascii "0:03:00"⟩],false⟩ =
    false := by kernel_rfl
example : verify ⟨[],[],true⟩ = false := by kernel_rfl

def read (s : String) : Option Program :=
  match lexAll s with
  | .ok ts => parse ts
  | .error _ => none

def prefixText := "const df=new Intl.DurationFormat('en',{style:'digital'});"
def sample := "assert.sameValue(df.format({seconds:8}),'0:00:08',`safe`);"

example : ((read (prefixText ++ sample)).map verify) = some true := by kernel_rfl
example : read (prefixText ++ prefixText ++ sample) = none := by kernel_rfl
example : read (prefixText ++ "assert.sameValue(df.format({seconds:8}),'0:00:08',`${change()}`);")
    = none := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationDigital.passBoth
#print axioms JsProof.Objects.Intl.BindPair.bind
#print axioms JsProof.Objects.Intl.Duration.Render.Latin.formatted
#print axioms JsProof.Objects.Intl.Duration.Render.Latin.truncation
#print axioms JsProof.Objects.Intl.Duration.Render.Latin.noGrouping
end JsProof.Test262.IntlDurationDigital.Checks

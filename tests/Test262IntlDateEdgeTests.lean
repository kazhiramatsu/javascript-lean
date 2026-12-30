import Test262IntlDateEdge

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
namespace JsProof.Test262.IntlDateEdge.Checks
open Objects Values

def decode (s : String) : Option Program :=
  match lexAll s with
  | .ok t => parse t
  | .error _ => none


def checkScript (s : String) := (decode s).any verify

def single (shift expected : String) :=
  "var dtf=new Intl.DateTimeFormat();assert.sameValue(typeof dtf.formatToParts(end_of_time" ++
  shift ++ "), '" ++ expected ++ "');"

def pair (args : String) :=
  "const dtf=new Intl.DateTimeFormat();const date=Date.now();" ++
  "assert.throws(RangeError,function(){dtf.formatRange(" ++ args ++ ");});"

example : checkScript (single "- 1" "object") = true := by rfl
example : checkScript (single "+ 1" "object") = false := by rfl
example : decode (single "" "string") = none := by rfl
example : decode (single "+ 2" "object") = none := by rfl
example : checkScript (pair "date, start_of_time - 1") = true := by rfl
example : checkScript (pair "end_of_time+1,date") = true := by rfl
example : checkScript (pair "date,start_of_time") = false := by rfl
example : checkScript (pair "end_of_time,start_of_time") = false := by rfl
example : decode (pair "Date.now(),start_of_time-1") = none := by rfl
example : decode (pair "date,start_of_time-1" ++ "dtf=0;") = none := by rfl

example (now : Clock) :
    Effect ⟨true,true,[]⟩ ⟨.edge true none,some (.edge false none),false⟩ now :=
  effect rfl now

example (now : Clock) :
    ¬Row.Correct ⟨.clock,some (.edge true (some true)),false⟩ now := by
  rw [correct_iff]
  exact Bool.noConfusion

#print axioms JsProof.Test262.IntlDateEdge.passBoth
#print axioms JsProof.Objects.Intl.DateClip.agrees
#print axioms JsProof.Test262.IntlDateEdge.correct_iff
end JsProof.Test262.IntlDateEdge.Checks

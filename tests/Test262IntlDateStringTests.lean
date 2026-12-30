import Test262IntlDateString

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
namespace JsProof.Test262.IntlDateString.Checks
open Objects Values

def decode (s : String) : Option Program :=
  match lexAll s with
  | .ok t => parse t
  | .error _ => none


def checkScript (s : String) := (decode s).any verify


def head (s : String) := "var dtf=new Intl.DateTimeFormat();var dateTimeString='" ++ s ++
  "';assert.notSameValue(new Date(dateTimeString),NaN);"

def call (name arg : String) :=
  "assert.throws(RangeError,function(){dtf." ++ name ++ "(" ++ arg ++ ");});"

def iso := "1970-01-01T00:00:01.060Z"
def oneArg (s : String) := head s ++ call "format" "dateTimeString"

def ordered (x y : String) :=
  "const dtf=new Intl.DateTimeFormat();const dateTimeString='" ++ iso ++
  "';const date=new Date(dateTimeString);assert.notSameValue(date,NaN);" ++
  call "formatRangeToParts" x ++ call "formatRangeToParts" y

example : millis (Intl.Options.ascii iso) = some 1060 := by rfl
example : checkScript (oneArg iso) = true := by rfl
example : checkScript (oneArg "1970-02-29T01:20Z") = false := by rfl
example : checkScript (oneArg "1970") = false := by rfl
example : checkScript (ordered "dateTimeString,date" "date,dateTimeString") = true := by rfl
example : decode (ordered "date,dateTimeString" "dateTimeString,date") = none := by rfl
example : decode (head iso ++ call "format" "new Date(dateTimeString)") = none := by rfl
example : decode (oneArg iso ++ "date=undefined;") = none := by rfl

example (w : Dates.World Unit) :
    Identity.same (.object w.heap.nodes.length) (.primitive (.number .nan)) = false :=
  (Intl.DateString.allocated w 2 .invalid).2.2.2.2

#print axioms JsProof.Test262.IntlDateString.passBoth
#print axioms JsProof.Objects.Intl.DateString.overrides
#print axioms JsProof.Test262.IntlDateString.both
end JsProof.Test262.IntlDateString.Checks

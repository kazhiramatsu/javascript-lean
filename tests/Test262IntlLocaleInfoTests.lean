import Test262Reflexivity
import Test262IntlLocaleInfo

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleInfo.Checks
open Objects Values
open Intl.Options (ascii)

def shapeOK (s : String) (p : Profile := .shape) :=
  match lexAll s with
  | .ok ts => match parse ts with
    | some program => verify p program
    | _ => false
  | _ => false

example : shapeOK "assert(Array.isArray(new Intl.Locale('de').getCalendars()));assert(new Intl.Locale('de').getCalendars().length>0,'ok');" = true := by kernel_rfl
example : shapeOK "assert(Array.isArray(new Intl.Locale('de').getCalendars()));assert(new Intl.Locale('en').getCalendars().length>0,'ok');" = false := by kernel_rfl
example : shapeOK "assert.sameValue(new Intl.Locale('tr').getTimeZones(),undefined);" = true := by kernel_rfl
example : shapeOK "assert.sameValue(new Intl.Locale('en-US').getTimeZones(),undefined);" = false := by kernel_rfl
example : verify .shape (.numbering .de 2) = false := rfl
example : verify .compare (.sortedZones .en) = false := rfl
example : verify .shape (.zones .us) = false := rfl
example : verify .shape (.cycleList .sv [ascii "h11",ascii "h12",ascii "h23"]) = false := rfl

def checkTag (inc : String) :=
  "var tags=['ja'];for(var i=0;i<tags.length;i" ++ inc ++ "){var tag=tags[i];" ++
  "assert(Array.isArray(new Intl.Locale(tag).getCollations()),'left'+tag+'right');}"
example : shapeOK (checkTag "++") = true := by kernel_rfl
example : shapeOK (checkTag "\n++") = false := by kernel_rfl

def throwLine (trivia : String) :=
  "const output = new Intl.Locale('ko').getHourCycles();assert(output.length>0,'ok');" ++
  "output.forEach(hc=>{if(!['h24','h23','h12','h11'].includes(hc))throw" ++ trivia ++ "new Test262Error();});"
example : shapeOK (throwLine " ") = true := by kernel_rfl
example : shapeOK (throwLine "/*\n*/") = false := by kernel_rfl

example (d : Intl.Info.Data) :
    Observation d (.sortedZones .us) :=
  verified (site := .compare) (p := .sortedZones .us) rfl d trivial

#print axioms JsProof.Objects.Intl.Info.sorted_copy
#print axioms JsProof.Test262.IntlLocaleInfo.passBoth
end JsProof.Test262.IntlLocaleInfo.Checks

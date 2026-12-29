import Test262TemporalSeriesFragments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.TemporalSeries.Control
open Objects.Temporal Objects.Temporal.Civil

def actions : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← Parser.action .date ts
    return a :: (← actions n t)

def accepts (source : String) :=
  ((do
    let ts ← lexAll source
    let (c,t) ← TemporalDay.Parser.setup ts
    let xs ← actions 5 t
    return Program.mk ⟨c,.date⟩ xs) : Option Program).any check

def header := "const calendar='gregory'; const options={overflow:'reject'};\n"

def pair (n : String) (code : String) (expected : String) (message : String := "${monthCode}") :=
  header ++ "const previous=Temporal.PlainDate.from({year:1999,monthCode:'M05',day:31,calendar},options);\n" ++
  "[[" ++ n ++ ",'" ++ code ++ "']].forEach(function ([month,monthCode]) {\n" ++
  "TemporalHelpers.assertPlainDate(previous.with({monthCode}),1999,month,monthCode," ++ expected ++
  ",`shorter " ++ message ++ "`,'ce',1999);\n" ++
  "assert.throws(RangeError,function(){ previous.with({monthCode},options); },`reject ${monthCode}`);\n});\n"

def loop (code : String) (n : String) (name : String) :=
  header ++ "for (const monthCode of ['" ++ code ++ "']) {\n" ++
  "const fresh=Temporal.PlainDate.from({year:2000,monthCode,day:29,calendar},options);\n" ++
  "TemporalHelpers.assertPlainDate(fresh.with({year:2001}),2001,Number(monthCode.slice(" ++ n ++
  ")),monthCode,28,`month ${monthCode} and ${monthCode}`,'ce',2001);\n" ++
  "assert.throws(RangeError,function(){" ++ name ++
  ".with({year:2001},options);},`reject ${monthCode}`);\n}\n"

theorem paired : accepts (pair "4" "M04" "30") = true := by kernel_rfl
theorem independent : accepts (pair "6" "M04" "30") = false := by kernel_rfl
theorem wrongDay : accepts (pair "4" "M04" "29") = false := by kernel_rfl
theorem noOverflow : accepts (pair "3" "M03" "31") = false := by kernel_rfl
theorem byCode : accepts (loop "M02" "1" "fresh") = true := by kernel_rfl
theorem otherMonth : accepts (loop "M03" "1" "fresh") = false := by kernel_rfl
theorem wrongStart : accepts (loop "M02" "0" "fresh") = false := by kernel_rfl
theorem wrongName : accepts (loop "M02" "1" "prior") = false := by kernel_rfl
theorem escaped :
    accepts (loop "M02" "1" "fresh" ++
      "assert.throws(RangeError,function(){fresh.with({year:2001},options);},'outside');") = false :=
  by kernel_rfl
theorem injected :
    accepts (pair "4" "M04" "30" "${monthCode.trim()}") = false :=
  by kernel_rfl
theorem noSuffix : accepts (pair "4" "M04" "30" ++ "sideEffect();") = false := by kernel_rfl

end JsProof.Test262.TemporalSeries.Control

#print axioms JsProof.Test262.TemporalSeries.calls
#print axioms JsProof.Test262.TemporalSeries.parameters
#print axioms JsProof.Test262.TemporalSeries.body
#print axioms JsProof.Test262.TemporalSeries.prepare
#print axioms JsProof.Test262.TemporalSeries.visit
#print axioms JsProof.Test262.TemporalSeries.iterate
#print axioms JsProof.Test262.TemporalSeries.execute
#print axioms JsProof.Test262.TemporalSeries.verified
#print axioms JsProof.Test262.TemporalSeries.Fragments.pass
#print axioms JsProof.Test262.TemporalSeries.Control.paired
#print axioms JsProof.Test262.TemporalSeries.Control.independent
#print axioms JsProof.Test262.TemporalSeries.Control.wrongDay
#print axioms JsProof.Test262.TemporalSeries.Control.noOverflow
#print axioms JsProof.Test262.TemporalSeries.Control.byCode
#print axioms JsProof.Test262.TemporalSeries.Control.otherMonth
#print axioms JsProof.Test262.TemporalSeries.Control.wrongStart
#print axioms JsProof.Test262.TemporalSeries.Control.wrongName
#print axioms JsProof.Test262.TemporalSeries.Control.escaped
#print axioms JsProof.Test262.TemporalSeries.Control.injected
#print axioms JsProof.Test262.TemporalSeries.Control.noSuffix

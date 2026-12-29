import Test262TemporalRows
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
namespace JsProof.Test262.TemporalRows.Control
open Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (key)
open TemporalBoundary (Start)
open TemporalMove (Context)

def c : Context := ⟨⟨.fixed .gregory,.date⟩,false⟩
def jan : Start := ⟨{year:=some 2024,month:=some 1,day:=some 31},true⟩
def outerScript : List Action := [.plain .calendar,.plain .options,.plain (.date (key "jan") jan),
  .plain (.duration (key "plusMonth") {months:=1}),.plain (.duration (key "plusYear") {years:=1})]
def feb : Code := ⟨2,false⟩
def expected (year : Int) (day : Nat) : View :=
  ⟨year,0,"",some day,none,some ⟨"ce",year⟩⟩
def one : Entry := ⟨key "plusMonth",2,feb⟩
def pair : Loop := ⟨.each,key "jan",[one],false,expected 2024 29,true⟩
def leap : Loop :=
  ⟨.codes 2024 29,key "local",[⟨key "plusYear",2,feb⟩],false,expected 2025 28,true⟩
def valid (l : Loop) := verify c (outerScript ++ [.loop l])

theorem callback : valid pair := by kernel_rfl
theorem codes : valid leap := by kernel_rfl
theorem freshEachTime : verify c (outerScript ++ [.loop leap,.loop leap]) := by kernel_rfl
theorem checkEveryRow :
    valid {pair with entries:=[one,⟨key "plusMonth",3,feb⟩]} = false := by kernel_rfl
theorem unknownName :
    valid {pair with entries:=[⟨key "unknown",2,feb⟩]} = false := by kernel_rfl
theorem wrongKind :
    valid {pair with entries:=[⟨key "jan",2,feb⟩]} = false := by kernel_rfl
theorem noVacuity : valid {pair with entries:=[]} = false := by kernel_rfl
theorem badConversion :
    valid {leap with entries:=[⟨key "plusYear",3,feb⟩]} = false := by kernel_rfl
theorem noBindingLeak :
    verify c (outerScript ++ [.loop leap,.loop {pair with source:=key "local"}]) = false := by kernel_rfl
theorem missingRejection :
    valid {leap with mode:=.codes 2024 28} = false := by kernel_rfl
theorem prematureReject : valid {pair with reject:=true} = false := by kernel_rfl

def scriptText (arg msg : String) :=
  "[[plusMonth,2,'M02'],].forEach(function ([months,month,monthCode]) {" ++
  "TemporalHelpers.assertPlainDate(jan.add(months),2024,month,monthCode,29," ++
  msg ++ ",'ce',2024);assert.throws(RangeError,function(){jan.add(" ++
  arg ++ ",options);},`reject ${monthCode}`);});"
def message := "`go to ${monthCode}`"
def forOf (slice : String) :=
  "for(const monthCode of ['M02']){" ++
  "const local=Temporal.PlainDate.from({year:2024,monthCode,day:29,calendar},options);" ++
  "TemporalHelpers.assertPlainDate(local.add(plusYear),2025,Number(monthCode.slice(" ++
  slice ++ ")),monthCode,28,`month ${monthCode}`,'ce',2025);" ++
  "assert.throws(RangeError,function(){local.add(plusYear,options);},`no ${monthCode}`);}"

theorem parsed : read c (scriptText "months" message) = some (.loop pair) := by kernel_rfl
theorem parsedLoop : read c (forOf "1") = some (.loop leap) := by kernel_rfl
theorem substituted : read c (scriptText "plusYear" message) = none := by kernel_rfl
theorem wrongSlice : read c (forOf "0") = none := by kernel_rfl
theorem callInMessage :
    read c (scriptText "months" "`test ${monthCode.toString()}`") = none := by kernel_rfl
theorem hidden : read c (forOf "1" ++ "throw 1;") = none := by kernel_rfl
theorem noBuiltinShadow : read c "const Number=new Temporal.Duration(1);" = none := by kernel_rfl
theorem noParameterShadow : read c "const months=new Temporal.Duration(1);" = none := by kernel_rfl

end JsProof.Test262.TemporalRows.Control

#print axioms JsProof.Test262.TemporalRows.parameters
#print axioms JsProof.Test262.TemporalRows.waiting
#print axioms JsProof.Test262.TemporalRows.pushState
#print axioms JsProof.Test262.TemporalRows.scope
#print axioms JsProof.Test262.TemporalRows.resolved
#print axioms JsProof.Test262.TemporalRows.body
#print axioms JsProof.Test262.TemporalRows.prepare
#print axioms JsProof.Test262.TemporalRows.destructured
#print axioms JsProof.Test262.TemporalRows.visit
#print axioms JsProof.Test262.TemporalRows.iterate
#print axioms JsProof.Test262.TemporalRows.execute
#print axioms JsProof.Test262.TemporalRows.realized
#print axioms JsProof.Test262.TemporalRows.verified
#print axioms JsProof.Test262.TemporalRows.Staged.join
#print axioms JsProof.Test262.TemporalRows.Staged.finish
#print axioms JsProof.Test262.TemporalRows.Staged.pass
#print axioms JsProof.Test262.TemporalRows.valueOf
#print axioms JsProof.Test262.TemporalRows.missing
#print axioms JsProof.Test262.TemporalRows.Control.callback
#print axioms JsProof.Test262.TemporalRows.Control.codes
#print axioms JsProof.Test262.TemporalRows.Control.freshEachTime
#print axioms JsProof.Test262.TemporalRows.Control.checkEveryRow
#print axioms JsProof.Test262.TemporalRows.Control.unknownName
#print axioms JsProof.Test262.TemporalRows.Control.wrongKind
#print axioms JsProof.Test262.TemporalRows.Control.noVacuity
#print axioms JsProof.Test262.TemporalRows.Control.badConversion
#print axioms JsProof.Test262.TemporalRows.Control.noBindingLeak
#print axioms JsProof.Test262.TemporalRows.Control.missingRejection
#print axioms JsProof.Test262.TemporalRows.Control.prematureReject
#print axioms JsProof.Test262.TemporalRows.Control.parsed
#print axioms JsProof.Test262.TemporalRows.Control.parsedLoop
#print axioms JsProof.Test262.TemporalRows.Control.substituted
#print axioms JsProof.Test262.TemporalRows.Control.wrongSlice
#print axioms JsProof.Test262.TemporalRows.Control.callInMessage
#print axioms JsProof.Test262.TemporalRows.Control.hidden
#print axioms JsProof.Test262.TemporalRows.Control.noBuiltinShadow
#print axioms JsProof.Test262.TemporalRows.Control.noParameterShadow

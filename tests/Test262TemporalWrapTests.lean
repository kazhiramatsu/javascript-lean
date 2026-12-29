import Test262TemporalWrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalWrap.Control
open Objects.Temporal Objects.Temporal.Civil GeneratorMeta
open TemporalMove (Context)
def greg : Context := ⟨⟨.fixed .gregory,.date⟩,false⟩
def day (m d : Nat) : TemporalBoundary.Start :=
  ⟨{year:=some 2024,month:=some m,day:=some d},false⟩
def finish := (key "end",day 2 29)
def measure : Assertion :=
  ⟨.inlineValue (day 1 30),.named (key "end"),{days:=30},none,ascii "gap ("⟩
def block : Block := ⟨[finish],true,[measure]⟩
def single : Assertion := {measure with unit := some (ascii "months")}
def direct : Block := {block with loop := false,assertions := [single]}

theorem reuse : verify greg (true,[block,direct,block]) := by kernel_rfl
theorem reverse : verify {greg with sub := true}
    (false,[{block with assertions := [{measure with expected:={days:= -30}}]}]) := by kernel_rfl
theorem noCarry : verify greg (false,[block,{direct with dates:=[]}]) = false := by kernel_rfl
theorem noDup : Block.check greg false {block with dates:=[finish,finish]} = false := by kernel_rfl
theorem shadow : Block.check greg false
    {block with dates:=[finish,(unitKey,day 1 1)]} = false := by kernel_rfl
theorem noRead : Block.check greg false {block with assertions:=[single]} = false := by kernel_rfl
theorem noBinding : Block.check greg false {direct with assertions:=[measure]} = false := by kernel_rfl
theorem noMonth : Block.check greg false
    {block with assertions:=[{measure with expected:={months:=1}}]} = false := by kernel_rfl
theorem laterFails : Block.check greg false
    {block with assertions:=[measure,{measure with expected:={days:=31}}]} = false := by kernel_rfl
theorem noBody : Block.check greg false {block with assertions:=[]} = false := by kernel_rfl
theorem noBlock : verify greg (false,[]) = false := by kernel_rfl
theorem laterPolicy : (assemble [.body direct,.intro false]).isNone := by kernel_rfl
theorem template : (Parser.message (bytes "check (${largestUnit})`")).isSome := by kernel_rfl
theorem wrongInterpolation :
    (Parser.message (bytes "check (${largestUnit + 1})`")).isNone := by kernel_rfl
theorem escaped :
    (Parser.message (bytes "check (\\${largestUnit})`")).isNone := by kernel_rfl
theorem noNoise :
    (read greg "{ for (const largestUnit of [\"years\",\"months\"]) {} };").isNone := by kernel_rfl
theorem noReverse :
    (read greg "{ for (const largestUnit of [\"months\",\"years\"]) {} }").isNone := by kernel_rfl
theorem noSuffix :
    (read greg "{ const end = Temporal.PlainDate.from({ year: 2024, month: 2, day: 29, calendar }); } x").isNone := by kernel_rfl

end JsProof.Test262.TemporalWrap.Control

#print axioms JsProof.Test262.TemporalWrap.start
#print axioms JsProof.Test262.TemporalWrap.localNoHoist
#print axioms JsProof.Test262.TemporalWrap.compiled
#print axioms JsProof.Test262.TemporalWrap.other
#print axioms JsProof.Test262.TemporalWrap.retained
#print axioms JsProof.Test262.TemporalWrap.locals
#print axioms JsProof.Test262.TemporalWrap.blockNames
#print axioms JsProof.Test262.TemporalWrap.prepare
#print axioms JsProof.Test262.TemporalWrap.enter
#print axioms JsProof.Test262.TemporalWrap.exactDuration
#print axioms JsProof.Test262.TemporalWrap.recovers
#print axioms JsProof.Test262.TemporalWrap.callAll
#print axioms JsProof.Test262.TemporalWrap.closed
#print axioms JsProof.Test262.TemporalWrap.repeated
#print axioms JsProof.Test262.TemporalWrap.complete
#print axioms JsProof.Test262.TemporalWrap.runAll
#print axioms JsProof.Test262.TemporalWrap.realized
#print axioms JsProof.Test262.TemporalWrap.verified
#print axioms JsProof.Test262.TemporalWrap.Staged.append
#print axioms JsProof.Test262.TemporalWrap.Staged.finish
#print axioms JsProof.Test262.TemporalWrap.Staged.pass
#print axioms JsProof.Test262.TemporalWrap.Control.reuse
#print axioms JsProof.Test262.TemporalWrap.Control.reverse
#print axioms JsProof.Test262.TemporalWrap.Control.noCarry
#print axioms JsProof.Test262.TemporalWrap.Control.noDup
#print axioms JsProof.Test262.TemporalWrap.Control.shadow
#print axioms JsProof.Test262.TemporalWrap.Control.noRead
#print axioms JsProof.Test262.TemporalWrap.Control.noBinding
#print axioms JsProof.Test262.TemporalWrap.Control.noMonth
#print axioms JsProof.Test262.TemporalWrap.Control.laterFails
#print axioms JsProof.Test262.TemporalWrap.Control.noBody
#print axioms JsProof.Test262.TemporalWrap.Control.noBlock
#print axioms JsProof.Test262.TemporalWrap.Control.laterPolicy
#print axioms JsProof.Test262.TemporalWrap.Control.template
#print axioms JsProof.Test262.TemporalWrap.Control.wrongInterpolation
#print axioms JsProof.Test262.TemporalWrap.Control.escaped
#print axioms JsProof.Test262.TemporalWrap.Control.noNoise
#print axioms JsProof.Test262.TemporalWrap.Control.noReverse
#print axioms JsProof.Test262.TemporalWrap.Control.noSuffix

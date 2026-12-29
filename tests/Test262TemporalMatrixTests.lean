import Test262TemporalMatrix
import Test262ReplayFragments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMatrix.Control
open Objects.Temporal Objects.Temporal.Civil GeneratorMeta
open TemporalMove (Context)

def greg : Context := ⟨⟨.fixed .gregory,.date⟩,false⟩
def jan : TemporalBoundary.Start := ⟨{year:=some 2024,month:=some 1,day:=some 31},false⟩
def mar : TemporalBoundary.Start := ⟨{year:=some 2024,month:=some 3,day:=some 30},false⟩
def prefixItems : List TemporalMove.Statement :=
  [.calendar,.date (key "small") jan,.date (key "big") mar]
def months : Case := ⟨ascii "months",{months:=1,days:=30}⟩
def weeks : Case := ⟨ascii "weeks",{weeks:=8,days:=3}⟩
def period : Row := ⟨key "small",key "big",ascii "gap",[months,weeks]⟩
def empty : Row := {period with units := []}
def pack (rows : List Row) : Program := ⟨prefixItems,rows,.plain⟩

theorem separate : verify greg (pack [period,period]) := by kernel_rfl
theorem emptyFirst : verify greg (pack [empty,period]) := by kernel_rfl
theorem noRows : verify greg (pack []) = false := by kernel_rfl
theorem noUnits : verify greg (pack [empty]) = false := by kernel_rfl
theorem noSkip : verify greg (pack [{empty with second := key "absent"},period]) = false :=
    by kernel_rfl
theorem reversed : verify {greg with sub := true} (pack [period]) = false := by kernel_rfl
theorem shadow : verify greg {pack [period] with
    declarations := prefixItems ++ [.date (key "tests") jan]} = false := by kernel_rfl
theorem wrongTail : verify greg (pack [period,{period with
    units := [weeks,{months with expected := {months:=1,days:=29}}]}]) = false := by kernel_rfl
theorem badType : verify greg (pack [{period with first := key "calendar"}]) = false :=
    by kernel_rfl
theorem noSeparator : (assemble [.start,.row period false,.row period false,
    .finish .plain]).isNone := by kernel_rfl
theorem noTrailingSource : (assemble [.start,.row period true,.finish .plain,
    .declare .calendar]).isNone := by kernel_rfl
theorem ending : (assemble [.start,.row period true,.row period false,
    .finish .appended]).isSome := by kernel_rfl

theorem emptyStatements :
    read greg "const calendar = \"gregory\";; /* no effects */ ;" =
      some (.declare .calendar) := by kernel_rfl
theorem expressionAfter :
    (read greg "const calendar = \"gregory\";; 1;").isNone := by kernel_rfl
theorem extraDeclaration :
    (read greg "const calendar = \"gregory\";; const tests = [];").isNone := by kernel_rfl

theorem description : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr);\n  }\n}\n").isSome := by kernel_rfl
theorem interpolation : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, `${descr} (largestUnit = ${largestUnit})`);\n  }\n}\n").isSome := by kernel_rfl
theorem additional : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr + ` (largest unit ${largestUnit})`);\n  }\n}\n").isSome := by kernel_rfl
theorem arrayHole : (read greg
    "[\n    small,, big, \"case 0\",\n    [\"years\", 0, 1, 0, 30],\n    [\"months\", 0, 1, 0, 30],\n    [\"weeks\", 0, 0, 8, 3],\n    [\"days\", 0, 0, 0, 59],\n  ]").isNone := by kernel_rfl
theorem badUnit : (read greg
    "[\n    small, big, \"case 0\",\n    [\"years\", -0, 1, 0, 30],\n    [\"months\", 0, 1, 0, 30],\n    [\"weeks\", 0, 0, 8, 3],\n    [\"days\", 0, 0, 0, 59],\n  ]").isNone := by kernel_rfl
theorem drop : (read greg
    "];\nfor (const [one, two, descr, units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr);\n  }\n}\n").isNone := by kernel_rfl
theorem dots : (read greg
    "];\nfor (const [one, two, descr, . . .units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr);\n  }\n}\n").isNone := by kernel_rfl
theorem renamed : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(two.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr);\n  }\n}\n").isNone := by kernel_rfl
theorem getter : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { get largestUnit() {} }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr);\n  }\n}\n").isNone := by kernel_rfl
theorem wrongTailTime : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 1, descr);\n  }\n}\n").isNone := by kernel_rfl
theorem dynamic : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, `${f()} (largestUnit = ${largestUnit})`);\n  }\n}\n").isNone := by kernel_rfl
theorem after : (read greg
    "];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr);\n  }\n}\n\nf()\n").isNone := by kernel_rfl
theorem readRow : (read greg
    "[\n    small, big, \"case 0\",\n    [\"years\", 0, 1, 0, 30],\n    [\"months\", 0, 1, 0, 30],\n    [\"weeks\", 0, 0, 8, 3],\n    [\"days\", 0, 0, 0, 59],\n  ]").isSome := by kernel_rfl
theorem ymArity : (read greg
    "[a,b,\"\",[\"years\",2,1]],").isNone := by kernel_rfl
theorem threeElements : (read ⟨⟨.fixed .gregory,.yearMonth⟩,false⟩
    "[a,b,'',['months',0,1]],").isSome := by kernel_rfl

end JsProof.Test262.TemporalMatrix.Control

#print axioms JsProof.Test262.TemporalMatrix.Control.emptyStatements
#print axioms JsProof.Test262.TemporalMatrix.Control.expressionAfter
#print axioms JsProof.Test262.TemporalMatrix.Control.extraDeclaration
#print axioms JsProof.Test262.TemporalMatrix.Control.separate
#print axioms JsProof.Test262.TemporalMatrix.Control.emptyFirst
#print axioms JsProof.Test262.TemporalMatrix.Control.noRows
#print axioms JsProof.Test262.TemporalMatrix.Control.noUnits
#print axioms JsProof.Test262.TemporalMatrix.Control.noSkip
#print axioms JsProof.Test262.TemporalMatrix.Control.reversed
#print axioms JsProof.Test262.TemporalMatrix.Control.shadow
#print axioms JsProof.Test262.TemporalMatrix.Control.wrongTail
#print axioms JsProof.Test262.TemporalMatrix.Control.badType
#print axioms JsProof.Test262.TemporalMatrix.Control.noSeparator
#print axioms JsProof.Test262.TemporalMatrix.Control.noTrailingSource
#print axioms JsProof.Test262.TemporalMatrix.Control.ending
#print axioms JsProof.Test262.TemporalMatrix.Control.description
#print axioms JsProof.Test262.TemporalMatrix.Control.interpolation
#print axioms JsProof.Test262.TemporalMatrix.Control.additional
#print axioms JsProof.Test262.TemporalMatrix.Control.arrayHole
#print axioms JsProof.Test262.TemporalMatrix.Control.badUnit
#print axioms JsProof.Test262.TemporalMatrix.Control.drop
#print axioms JsProof.Test262.TemporalMatrix.Control.dots
#print axioms JsProof.Test262.TemporalMatrix.Control.renamed
#print axioms JsProof.Test262.TemporalMatrix.Control.getter
#print axioms JsProof.Test262.TemporalMatrix.Control.wrongTailTime
#print axioms JsProof.Test262.TemporalMatrix.Control.dynamic
#print axioms JsProof.Test262.TemporalMatrix.Control.after
#print axioms JsProof.Test262.TemporalMatrix.Control.readRow
#print axioms JsProof.Test262.TemporalMatrix.Control.ymArity
#print axioms JsProof.Test262.TemporalMatrix.Control.threeElements
#print axioms JsProof.Test262.TemporalMatrix.row
#print axioms JsProof.Test262.TemporalMatrix.Staged.append
#print axioms JsProof.Test262.TemporalMatrix.Staged.finish
#print axioms JsProof.Test262.TemporalMatrix.Ready.keep
#print axioms JsProof.Test262.TemporalMatrix.available
#print axioms JsProof.Test262.TemporalMatrix.close
#print axioms JsProof.Test262.TemporalMatrix.take
#print axioms JsProof.Test262.TemporalMatrix.pattern
#print axioms JsProof.Test262.TemporalMatrix.walk
#print axioms JsProof.Test262.TemporalMatrix.loop
#print axioms JsProof.Test262.TemporalMatrix.putFresh
#print axioms JsProof.Test262.TemporalMatrix.longer
#print axioms JsProof.Test262.TemporalMatrix.beyondEnd
#print axioms JsProof.Test262.TemporalMatrix.extend
#print axioms JsProof.Test262.TemporalMatrix.collectRest
#print axioms JsProof.Test262.TemporalMatrix.splitRow
#print axioms JsProof.Test262.TemporalMatrix.make
#print axioms JsProof.Test262.TemporalMatrix.literal
#print axioms JsProof.Test262.TemporalMatrix.held
#print axioms JsProof.Test262.TemporalMatrix.units
#print axioms JsProof.Test262.TemporalMatrix.Source.keep
#print axioms JsProof.Test262.TemporalMatrix.Stored.keep
#print axioms JsProof.Test262.TemporalMatrix.stored
#print axioms JsProof.Test262.TemporalMatrix.rows
#print axioms JsProof.Test262.TemporalMatrix.Case.names
#print axioms JsProof.Test262.TemporalMatrix.Slot.names
#print axioms JsProof.Test262.TemporalMatrix.exactAmount
#print axioms JsProof.Test262.TemporalMatrix.called
#print axioms JsProof.Test262.TemporalMatrix.inner
#print axioms JsProof.Test262.TemporalMatrix.outer
#print axioms JsProof.Test262.TemporalMatrix.noHoist
#print axioms JsProof.Test262.TemporalMatrix.declarations
#print axioms JsProof.Test262.TemporalMatrix.realized
#print axioms JsProof.Test262.TemporalMatrix.verified
#print axioms JsProof.Test262.TemporalMatrix.Staged.pass

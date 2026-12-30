import Test262OperatorBoxes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.OperatorBoxes.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

open GeneratorMeta (num)
example : primitive (.array [num 3,num 5]) none =
    some (.normal (.primitive (.text [51,44,53])),
      [inherited joinFn,inherited stringFn,inherited ObjectBox.Brand.ordinary.method]) := by kernel_rfl

example : primitive (.array [num 3,num 5]) (some .number) =
    some (.normal (.primitive (.text [51,44,53])),
      [inherited joinFn,inherited stringFn,inherited ObjectBox.Brand.ordinary.method]) := by kernel_rfl

example : inspect "if (new Number() + '' !== \"0\") {throw new Test262Error('test' + (new Number() + ''));}" = some true := by kernel_rfl
example : inspect "if (new Number(Number.NaN) + '' !== \"NaN\") {throw new Test262Error('test' + (new Number(Number.NaN) + ''));}" = some true := by kernel_rfl
example : inspect "if (new Number(null) + '' !== \"0\") {throw new Test262Error('test' + (new Number(null) + ''));}" = some true := by kernel_rfl
example : inspect "if (new Number(void 0) + '' !== \"NaN\") {throw new Test262Error('test' + (new Number(void 0) + ''));}" = some true := by kernel_rfl
example : inspect "if (new Boolean(false) + '' !== \"false\") {throw new Test262Error('test' + (Number(new Boolean(false))));}" = some true := by kernel_rfl
example : inspect "if (new Array(3,7,15) + '' !== \"3,7,15\") {throw new Test262Error('test' + (new Array(3,7,15) + ''));}" = some true := by kernel_rfl
example : inspect "if (+(new Boolean(false)) !== +0) {throw new Test262Error('test' + (+(new Boolean(false))));} else {if (1/+(new Boolean(false)) !== Number.POSITIVE_INFINITY) {throw new Test262Error('test');}}" = some true := by kernel_rfl
example : inspect "if (+(new Number(null)) !== 0) {throw new Test262Error('test' + (+(new Number(null))));} else {if (1/+(new Number(null)) !== Number.POSITIVE_INFINITY) {throw new Test262Error('test');}}" = some true := by kernel_rfl
example : inspect "if (isNaN(+(new Array(5,12,17))) !== true) {throw new Test262Error('test' + (+(new Array(5,12,17))));}" = some true := by kernel_rfl
example : inspect "if (isNaN(+(new Number(8)) !== true)) {throw new Test262Error('test' + (+(new Number(8))));}" = some true := by kernel_rfl
example : inspect "if (isNaN(+(new Number(Number.NaN)) !== true)) {throw new Test262Error('test' + (+(new Number(Number.NaN))));}" = some true := by kernel_rfl
example : inspect "if (+(new Number(true)) !== 1) {throw new Test262Error('test' + (+(new Number(true))));}" = some true := by kernel_rfl
example : inspect "if (isNaN(+(new Number(false))) !== false) {throw new Test262Error('test' + (+(new Number(false))));}" = some true := by kernel_rfl
example : inspect "var myobj1 = {ToNumber: function(){return 12;},toString: function(){return 'abc';},valueOf: function(){return '97';}};if (+(myobj1) !== 97) {throw new Test262Error('test' + (+(myobj1)));}" = some true := by kernel_rfl
example : inspect "var myobj2 = {toNumber: function(){return 13;},toString: function(){return '97';},valueOf: function(){return {};}};if (myobj2 + '' !== \"97\") {throw new Test262Error('test' + (myobj2 + ''));}" = some true := by kernel_rfl
example : inspect "var myobj3 = {ToNumber: function(){return 14;}};if (myobj3 + '' !== \"[object Object]\") {throw new Test262Error('test' + (myobj3 + ''));}" = some true := by kernel_rfl
example : inspect "var myobj4 = {ToNumber: function(){return 15;},toString: function(){return '91';}};if (+(myobj4) !== 91) {throw new Test262Error('test' + (+(myobj4)));}" = some true := by kernel_rfl
example : inspect "var myobj5 = {ToNumber: function(){return 16;}};if (isNaN(+(myobj5)) !== true) {throw new Test262Error('test' + (+(myobj5)));}" = some true := by kernel_rfl
example : inspect "if (+(new Number(-0)) !== 0) {throw new Test262Error('test' + (+(new Number(-0))));} else {if (1/+(new Number(-0)) !== Number.POSITIVE_INFINITY) {throw new Test262Error('test');}}" = some false := by kernel_rfl
example : inspect "if (isNaN(+(new Number(8))) !== true) {throw new Test262Error('test' + (+(new Number(8))));}" = some false := by kernel_rfl
example : inspect "if (new Array(2,7) + '' !== \"27\") {throw new Test262Error('test' + (new Array(2,7) + ''));}" = some false := by kernel_rfl
example : inspect "if (new Number(null) + '' !== \"null\") {throw new Test262Error('test' + (new Number(null) + ''));}" = some false := by kernel_rfl
example : inspect "var myobj1 = {ToNumber: function(){return 42;}};if (+(myobj1) !== 42) {throw new Test262Error('test' + (+(myobj1)));}" = some false := by kernel_rfl
example : inspect "var myobj1 = {ToNumber: function(){return 5;},toString: function(){return 6;},valueOf: function(){return 7;}};if (+(myobj1) !== 6) {throw new Test262Error('test' + (+(myobj1)));}" = some false := by kernel_rfl
example : inspect "if (new Array(5) + '' !== \"\") {throw new Test262Error('test' + (new Array(5) + ''));}" = none := by kernel_rfl
example : inspect "if (new Array(1,2,) + '' !== \"1,2\") {throw new Test262Error('test' + (new Array(1,2,) + ''));}" = none := by kernel_rfl
example : inspect "if (+(new Function()) !== 0) {throw new Test262Error('test' + (+(new Function())));}" = none := by kernel_rfl
example : inspect "if (new Number(Number['NaN']) + '' !== \"NaN\") {throw new Test262Error('test' + (new Number(Number.NaN) + ''));}" = none := by kernel_rfl
example : inspect "if (new Number() + '' !== \"0\") {throw\nnew Test262Error('test' + (new Number() + ''));}" = none := by kernel_rfl
example : inspect "var myobj2 = {toNumber: function(){return\n13;},toString: function(){return '97';},valueOf: function(){return {};}};if (myobj2 + '' !== \"97\") {throw new Test262Error('test' + (myobj2 + ''));}" = none := by kernel_rfl
example : inspect "var myobj4 = {ToNumber: function(){return 14;}};if (myobj3 + '' !== \"[object Object]\") {throw new Test262Error('test' + (myobj3 + ''));}" = none := by kernel_rfl
example : inspect "if (+(new Boolean(false)) !== +0) {throw new Test262Error('test' + (+(new Boolean(false))));} else if {if (1/+(new Boolean(false)) !== Number.POSITIVE_INFINITY) {throw new Test262Error('test');}}" = none := by kernel_rfl
example : inspect "if (isNaN(+(new Array(5,12,17))) != true) {throw new Test262Error('test' + (+(new Array(5,12,17))));}" = none := by kernel_rfl
example : inspect "if (+(new Number(null)) !== 0) {throw new Test262Error('test' + (+(new Number(null))));} else {if (2/+(new Number(null)) !== Number.POSITIVE_INFINITY) {throw new Test262Error('test');}}" = none := by kernel_rfl
example : inspect "if (new Number(Number.NaN) + '' !== \"NaN\") {throw new Test262Error('test' + (new Number(Number.NaN) + ''));};" = none := by kernel_rfl
example : inspect "var myobj1={ToNumber:function(){return 9;},toString:function(){return '845';},valueOf:function(){return '9876543210';}}; if (+(myobj1)!==9876543210) {throw new Test262Error('value');}" = some true := by kernel_rfl
example : inspect "var myobj1={toNumber:function(){return 43;},toString:function(){return 67890},valueOf:function(){return {}}}; if (myobj1+''!=='67890') {throw new Test262Error('value');}" = some true := by kernel_rfl

end JsProof.Test262.OperatorBoxes.Tests

#print axioms JsProof.Test262.OperatorBoxes.arrayProto
#print axioms JsProof.Test262.OperatorBoxes.stringFn
#print axioms JsProof.Test262.OperatorBoxes.joinFn
#print axioms JsProof.Test262.OperatorBoxes.arrayPrototype
#print axioms JsProof.Test262.OperatorBoxes.initial
#print axioms JsProof.Test262.OperatorBoxes.installed
#print axioms JsProof.Test262.OperatorBoxes.makeArray
#print axioms JsProof.Test262.OperatorBoxes.Distributed
#print axioms JsProof.Test262.OperatorBoxes.made_iff
#print axioms JsProof.Test262.OperatorBoxes.base
#print axioms JsProof.Test262.OperatorBoxes.joinOps
#print axioms JsProof.Test262.OperatorBoxes.asValue
#print axioms JsProof.Test262.OperatorBoxes.joined
#print axioms JsProof.Test262.OperatorBoxes.Joined
#print axioms JsProof.Test262.OperatorBoxes.joined_iff
#print axioms JsProof.Test262.OperatorBoxes.dispatch
#print axioms JsProof.Test262.OperatorBoxes.convertMethod
#print axioms JsProof.Test262.OperatorBoxes.conversion
#print axioms JsProof.Test262.OperatorBoxes.arithmetic
#print axioms JsProof.Test262.OperatorBoxes.selected
#print axioms JsProof.Test262.OperatorBoxes.Constructor
#print axioms JsProof.Test262.OperatorBoxes.Constructor.kind
#print axioms JsProof.Test262.OperatorBoxes.functionField
#print axioms JsProof.Test262.OperatorBoxes.Methods
#print axioms JsProof.Test262.OperatorBoxes.Methods.fields
#print axioms JsProof.Test262.OperatorBoxes.Input
#print axioms JsProof.Test262.OperatorBoxes.normal
#print axioms JsProof.Test262.OperatorBoxes.normal_iff
#print axioms JsProof.Test262.OperatorBoxes.init
#print axioms JsProof.Test262.OperatorBoxes.empty
#print axioms JsProof.Test262.OperatorBoxes.Introduced
#print axioms JsProof.Test262.OperatorBoxes.init_iff
#print axioms JsProof.Test262.OperatorBoxes.primitive
#print axioms JsProof.Test262.OperatorBoxes.id
#print axioms JsProof.Test262.OperatorBoxes.entered
#print axioms JsProof.Test262.OperatorBoxes.inherited
#print axioms JsProof.Test262.OperatorBoxes.named
#print axioms JsProof.Test262.OperatorBoxes.prefers_value
#print axioms JsProof.Test262.OperatorBoxes.object_fallback
#print axioms JsProof.Test262.OperatorBoxes.inherited_value
#print axioms JsProof.Test262.OperatorBoxes.no_override
#print axioms JsProof.Test262.OperatorBoxes.Test
#print axioms JsProof.Test262.OperatorBoxes.convert
#print axioms JsProof.Test262.OperatorBoxes.Converted
#print axioms JsProof.Test262.OperatorBoxes.convert_iff
#print axioms JsProof.Test262.OperatorBoxes.boolean
#print axioms JsProof.Test262.OperatorBoxes.compare
#print axioms JsProof.Test262.OperatorBoxes.comparison_first
#print axioms JsProof.Test262.OperatorBoxes.numeric_nan
#print axioms JsProof.Test262.OperatorBoxes.Row
#print axioms JsProof.Test262.OperatorBoxes.Program
#print axioms JsProof.Test262.OperatorBoxes.step
#print axioms JsProof.Test262.OperatorBoxes.Observed
#print axioms JsProof.Test262.OperatorBoxes.step_iff
#print axioms JsProof.Test262.OperatorBoxes.run
#print axioms JsProof.Test262.OperatorBoxes.Executed
#print axioms JsProof.Test262.OperatorBoxes.run_iff
#print axioms JsProof.Test262.OperatorBoxes.deterministic
#print axioms JsProof.Test262.OperatorBoxes.approved
#print axioms JsProof.Test262.OperatorBoxes.Runs
#print axioms JsProof.Test262.OperatorBoxes.approved_iff
#print axioms JsProof.Test262.OperatorBoxes.Lex.read
#print axioms JsProof.Test262.OperatorBoxes.Lex.scan
#print axioms JsProof.Test262.OperatorBoxes.Lex.Scanned
#print axioms JsProof.Test262.OperatorBoxes.lex
#print axioms JsProof.Test262.OperatorBoxes.scanned
#print axioms JsProof.Test262.OperatorBoxes.Read.numeric
#print axioms JsProof.Test262.OperatorBoxes.Read.argument
#print axioms JsProof.Test262.OperatorBoxes.Read.single
#print axioms JsProof.Test262.OperatorBoxes.Read.more
#print axioms JsProof.Test262.OperatorBoxes.Read.array
#print axioms JsProof.Test262.OperatorBoxes.Read.ctor
#print axioms JsProof.Test262.OperatorBoxes.Read.callback
#print axioms JsProof.Test262.OperatorBoxes.Read.maybe
#print axioms JsProof.Test262.OperatorBoxes.Read.declaration
#print axioms JsProof.Test262.OperatorBoxes.Read.Binding
#print axioms JsProof.Test262.OperatorBoxes.Read.subject
#print axioms JsProof.Test262.OperatorBoxes.Read.plus
#print axioms JsProof.Test262.OperatorBoxes.Read.appendEmpty
#print axioms JsProof.Test262.OperatorBoxes.Read.condition
#print axioms JsProof.Test262.OperatorBoxes.Read.diagnostic
#print axioms JsProof.Test262.OperatorBoxes.Read.assertion
#print axioms JsProof.Test262.OperatorBoxes.Read.pair
#print axioms JsProof.Test262.OperatorBoxes.Read.rows
#print axioms JsProof.Test262.OperatorBoxes.parse
#print axioms JsProof.Test262.OperatorBoxes.Pass
#print axioms JsProof.Test262.OperatorBoxes.verified
#print axioms JsProof.Test262.OperatorBoxes.Pass.replay

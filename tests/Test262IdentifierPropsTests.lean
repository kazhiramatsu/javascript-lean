import Test262IdentifierProps
import Test262IdentifierPropsParts
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.IdentifierProps.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var test;\nvar tokenCodes = {\n set if(value) { test = 'if'; },\n get if() { return 'if'; },\n set let(value) { test = 'let'; },\n get let() { return 'let'; },\n};\nvar arr = [\n  'let',\n  'if',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n  tokenCodes[propertyName] = 0;\n  assert.sameValue(test,propertyName,'Property \"' + propertyName + '\" sets correct value');\n}" = some true := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes.new = 'new';\nvar arr = [\n  'new',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = some true := by kernel_rfl
example : inspect "var tokenCodes = {\n    null: 'null',\n    break: 'break',\n    NaN: 'NaN',\n};\nvar arr = [\n  'null',\n  'break',\n  'NaN',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = some true := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes['true'] = 'true';\nvar arr = [\n  'true',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = some true := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes.let = 'let';\nvar arr = [\n  'let',\n  'let',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = some true := by kernel_rfl
example : inspect "var tokenCodes = {\n    null: 'null',\n    null: 'null',\n};\nvar arr = [\n  'null',\n  'null',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = some false := by kernel_rfl
example : inspect "var test;\nvar tokenCodes = {\n set new(value) { test = 'new'; },\n get new() { return 'new'; },\n};\nvar arr = [\n  'return',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n  tokenCodes[propertyName] = 0;\n  assert.sameValue(test,propertyName,'Property \"' + propertyName + '\" sets correct value');\n}" = some false := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes.new = 'new';\nvar arr = [\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = some false := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes['__proto__'] = '__proto__';\nvar arr = [\n  '__proto__',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = none := by kernel_rfl
example : inspect "var tokenCodes = {\n    hasOwnProperty: 'hasOwnProperty',\n};\nvar arr = [\n  'hasOwnProperty',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = none := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes['valueOf'] = 'valueOf';\nvar arr = [\n  'valueOf',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = none := by kernel_rfl
example : inspect "var test;\nvar tokenCodes = {\n set if(value) { test = 'if'; },\n get if() { return\n'if'; },\n set let(value) { test = 'let'; },\n get let() { return 'let'; },\n};\nvar arr = [\n  'let',\n  'if',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n  tokenCodes[propertyName] = 0;\n  assert.sameValue(test,propertyName,'Property \"' + propertyName + '\" sets correct value');\n}" = none := by kernel_rfl
example : inspect "var test;\nvar tokenCodes = {\n set if(value) { test = 'if'; },\n get for() { return 'if'; },\n set let(value) { test = 'let'; },\n get let() { return 'let'; },\n};\nvar arr = [\n  'let',\n  'if',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n  tokenCodes[propertyName] = 0;\n  assert.sameValue(test,propertyName,'Property \"' + propertyName + '\" sets correct value');\n}" = none := by kernel_rfl
example : inspect "var test;\nvar tokenCodes = {\n set if(value) { test = 'let'; },\n get if() { return 'if'; },\n set let(value) { test = 'let'; },\n get let() { return 'let'; },\n};\nvar arr = [\n  'let',\n  'if',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n  tokenCodes[propertyName] = 0;\n  assert.sameValue(test,propertyName,'Property \"' + propertyName + '\" sets correct value');\n}" = none := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes.new = 'new';\nvar arr = [\n  'new',\n];\nfor(var i=0; i < arr.length; i++){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = none := by kernel_rfl
example : inspect "var tokenCodes = {\n    null: 'null',\n    break: 'break',\n    NaN: 'NaN',\n};\nvar arr = [\n  'null',\n  'break',\n  'NaN',\n];\nfor(var i=0; i < arr.size; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = none := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes['true'] = 'false';\nvar arr = [\n  'true',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}" = none := by kernel_rfl
example : inspect "var test;\nvar tokenCodes = {\n set if(value) { test = 'if'; },\n get if() { return 'if'; },\n set let(value) { test = 'let'; },\n get let() { return 'let'; },\n};\nvar arr = [\n  'let',\n  'if',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n  tokenCodes[propertyName] = 1;\n  assert.sameValue(test,propertyName,'Property \"' + propertyName + '\" sets correct value');\n}" = none := by kernel_rfl
example : inspect "var tokenCodes = {};\ntokenCodes.new = 'new';\nvar arr = [\n  'new',\n];\nfor(var i=0; i < arr.length; ++i){\n var propertyName=arr[i];\n  assert(tokenCodes.hasOwnProperty(propertyName),'Property \"' + propertyName + '\" found');\n  assert.sameValue(tokenCodes[propertyName],propertyName,'Property \"' + propertyName + '\" has correct value');\n}x;" = none := by kernel_rfl

end JsProof.Test262.IdentifierProps.Tests

#print axioms JsProof.Test262.IdentifierProps.V
#print axioms JsProof.Test262.IdentifierProps.literal
#print axioms JsProof.Test262.IdentifierProps.ownName
#print axioms JsProof.Test262.IdentifierProps.receiver
#print axioms JsProof.Test262.IdentifierProps.Form
#print axioms JsProof.Test262.IdentifierProps.Form.pair
#print axioms JsProof.Test262.IdentifierProps.Closure
#print axioms JsProof.Test262.IdentifierProps.Layout
#print axioms JsProof.Test262.IdentifierProps.setter
#print axioms JsProof.Test262.IdentifierProps.pair
#print axioms JsProof.Test262.IdentifierProps.resolve
#print axioms JsProof.Test262.IdentifierProps.extend
#print axioms JsProof.Test262.IdentifierProps.Slot
#print axioms JsProof.Test262.IdentifierProps.Ordinary
#print axioms JsProof.Test262.IdentifierProps.frame
#print axioms JsProof.Test262.IdentifierProps.keeps
#print axioms JsProof.Test262.IdentifierProps.installed
#print axioms JsProof.Test262.IdentifierProps.previous
#print axioms JsProof.Test262.IdentifierProps.setFields
#print axioms JsProof.Test262.IdentifierProps.getFields
#print axioms JsProof.Test262.IdentifierProps.paired
#print axioms JsProof.Test262.IdentifierProps.proto
#print axioms JsProof.Test262.IdentifierProps.heap
#print axioms JsProof.Test262.IdentifierProps.Absent
#print axioms JsProof.Test262.IdentifierProps.assignment
#print axioms JsProof.Test262.IdentifierProps.Put
#print axioms JsProof.Test262.IdentifierProps.put
#print axioms JsProof.Test262.IdentifierProps.Distinct
#print axioms JsProof.Test262.IdentifierProps.Fresh
#print axioms JsProof.Test262.IdentifierProps.Defined
#print axioms JsProof.Test262.IdentifierProps.Built
#print axioms JsProof.Test262.IdentifierProps.build
#print axioms JsProof.Test262.IdentifierProps.old
#print axioms JsProof.Test262.IdentifierProps.build_ok
#print axioms JsProof.Test262.IdentifierProps.Event
#print axioms JsProof.Test262.IdentifierProps.Memory
#print axioms JsProof.Test262.IdentifierProps.recorded
#print axioms JsProof.Test262.IdentifierProps.dispatch
#print axioms JsProof.Test262.IdentifierProps.zero
#print axioms JsProof.Test262.IdentifierProps.readAt
#print axioms JsProof.Test262.IdentifierProps.writeAt
#print axioms JsProof.Test262.IdentifierProps.global
#print axioms JsProof.Test262.IdentifierProps.global_set
#print axioms JsProof.Test262.IdentifierProps.getter
#print axioms JsProof.Test262.IdentifierProps.setter_call
#print axioms JsProof.Test262.IdentifierProps.hasOwn
#print axioms JsProof.Test262.IdentifierProps.own_check
#print axioms JsProof.Test262.IdentifierProps.visit
#print axioms JsProof.Test262.IdentifierProps.Checked
#print axioms JsProof.Test262.IdentifierProps.checked
#print axioms JsProof.Test262.IdentifierProps.atIndex
#print axioms JsProof.Test262.IdentifierProps.head_at
#print axioms JsProof.Test262.IdentifierProps.Visits
#print axioms JsProof.Test262.IdentifierProps.run
#print axioms JsProof.Test262.IdentifierProps.actions
#print axioms JsProof.Test262.IdentifierProps.trace
#print axioms JsProof.Test262.IdentifierProps.last_write
#print axioms JsProof.Test262.IdentifierProps.plain
#print axioms JsProof.Test262.IdentifierProps.visits
#print axioms JsProof.Test262.IdentifierProps.AllSeen
#print axioms JsProof.Test262.IdentifierProps.Complete
#print axioms JsProof.Test262.IdentifierProps.executed
#print axioms JsProof.Test262.IdentifierProps.step
#print axioms JsProof.Test262.IdentifierProps.scan
#print axioms JsProof.Test262.IdentifierProps.Scanned
#print axioms JsProof.Test262.IdentifierProps.sound
#print axioms JsProof.Test262.IdentifierProps.lex
#print axioms JsProof.Test262.IdentifierProps.scanned
#print axioms JsProof.Test262.IdentifierProps.ascii
#print axioms JsProof.Test262.IdentifierProps.safe
#print axioms JsProof.Test262.IdentifierProps.take
#print axioms JsProof.Test262.IdentifierProps.label
#print axioms JsProof.Test262.IdentifierProps.string
#print axioms JsProof.Test262.IdentifierProps.Program
#print axioms JsProof.Test262.IdentifierProps.readAssignment
#print axioms JsProof.Test262.IdentifierProps.property
#print axioms JsProof.Test262.IdentifierProps.series
#print axioms JsProof.Test262.IdentifierProps.assignments
#print axioms JsProof.Test262.IdentifierProps.object
#print axioms JsProof.Test262.IdentifierProps.message
#print axioms JsProof.Test262.IdentifierProps.statements
#print axioms JsProof.Test262.IdentifierProps.parse
#print axioms JsProof.Test262.IdentifierProps.Parts.slice
#print axioms JsProof.Test262.IdentifierProps.Parts.append
#print axioms JsProof.Test262.IdentifierProps.Parts.more
#print axioms JsProof.Test262.IdentifierProps.Parts.Segment
#print axioms JsProof.Test262.IdentifierProps.Parts.Segment.pre
#print axioms JsProof.Test262.IdentifierProps.Parts.Segment.post
#print axioms JsProof.Test262.IdentifierProps.Parts.Whole
#print axioms JsProof.Test262.IdentifierProps.Parts.Source
#print axioms JsProof.Test262.IdentifierProps.Parts.pack
#print axioms JsProof.Test262.IdentifierProps.Parts.output
#print axioms JsProof.Test262.IdentifierProps.Parts.last
#print axioms JsProof.Test262.IdentifierProps.Parts.bytes_append
#print axioms JsProof.Test262.IdentifierProps.Parts.newline
#print axioms JsProof.Test262.IdentifierProps.Parts.combined
#print axioms JsProof.Test262.IdentifierProps.Parts.join
#print axioms JsProof.Test262.IdentifierProps.Parts.lexed
#print axioms JsProof.Test262.IdentifierProps.has
#print axioms JsProof.Test262.IdentifierProps.has_iff
#print axioms JsProof.Test262.IdentifierProps.unique
#print axioms JsProof.Test262.IdentifierProps.distinct
#print axioms JsProof.Test262.IdentifierProps.covered
#print axioms JsProof.Test262.IdentifierProps.subset
#print axioms JsProof.Test262.IdentifierProps.approved
#print axioms JsProof.Test262.IdentifierProps.Observed
#print axioms JsProof.Test262.IdentifierProps.evaluated
#print axioms JsProof.Test262.IdentifierProps.Pass
#print axioms JsProof.Test262.IdentifierProps.verified
#print axioms JsProof.Test262.IdentifierProps.Pass.replay

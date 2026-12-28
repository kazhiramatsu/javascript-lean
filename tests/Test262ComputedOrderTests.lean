import Test262ComputedOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedOrder.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem numericFirst :
    test "var object = { z:'Z', [42]:'K', [1]:'Q' }; assert.compareArray(Object.keys(object), ['1','42','z']);" = true := by kernel_rfl

theorem symAndPrototype :
    test "function ID(x){return x;} var sym1 = Symbol(); var sym2 = Symbol(); class C { [ID(sym2)](){return 'v'} z(){return 'r';} [sym1](){return 'b';} } assert.sameValue(new C()[sym2](),'v'); assert.compareArray(Object.getOwnPropertySymbols(C.prototype),[sym2,sym1]); assert.sameValue(Object.keys(C.prototype).length,0);" = true := by kernel_rfl

theorem staticOrder :
    test "class C { static z(){return 'Z';} static [3](){return 'Q'} } assert.compareArray(Object.getOwnPropertyNames(C), ['3','length','name','prototype','z']);" = true := by kernel_rfl

theorem dormant :
    test "var object = { *['k'](){ yield 3; yield 4; } }; assert.compareArray(Object.keys(object), ['k']);" = true := by kernel_rfl

theorem orderMismatch :
    test "var object = { z:'Z', [42]:'K', [1]:'Q' }; assert.compareArray(Object.keys(object), ['z','1','42']);" = false := by kernel_rfl

theorem symbolsDoNotCoalesce :
    test "var sym1=Symbol();var sym2=Symbol();var object = {[sym1]:'v'}; assert.compareArray(Object.getOwnPropertySymbols(object), [sym2]);" = false := by kernel_rfl

theorem missingIdentity :
    test "var object = { [ID(4)]:'Z' }; assert.sameValue(object[4],'Z');" = false := by kernel_rfl

theorem notEnumerable :
    test "class C { static z(){return 'Z';} } assert.compareArray(Object.keys(C),['z']);" = false := by kernel_rfl

theorem lineAfterReturn :
    test "class C { ['z'](){return\n'Z';} } assert.sameValue(new C().z(),'Z');" = false := by kernel_rfl

theorem wrongThis :
    test "class C { ['z'](){return 'Z';} } assert.sameValue(C.z(),'Z');" = false := by kernel_rfl

theorem generatorDoesNotReturnText :
    test "var object = { *['k'](){ yield 3; yield 4; } }; assert.sameValue(object.k(), 'k');" = false := by kernel_rfl

theorem rejectInjected :
    test "var object = { ['k']:'v' }; assert.sameValue(object.k, 'v'); var side=1;" = false := by kernel_rfl


end JsProof.Test262.ComputedOrder.Tests

#print axioms JsProof.Test262.ComputedOrder.Tokens
#print axioms JsProof.Test262.ComputedOrder.Tag
#print axioms JsProof.Test262.ComputedOrder.lex
#print axioms JsProof.Test262.ComputedOrder.Site
#print axioms JsProof.Test262.ComputedOrder.Env
#print axioms JsProof.Test262.ComputedOrder.Atom
#print axioms JsProof.Test262.ComputedOrder.Expr
#print axioms JsProof.Test262.ComputedOrder.ValueDef
#print axioms JsProof.Test262.ComputedOrder.Item
#print axioms JsProof.Test262.ComputedOrder.Query
#print axioms JsProof.Test262.ComputedOrder.Probe
#print axioms JsProof.Test262.ComputedOrder.Program
#print axioms JsProof.Test262.ComputedOrder.symbolKey
#print axioms JsProof.Test262.ComputedOrder.Atom.convert
#print axioms JsProof.Test262.ComputedOrder.Env.call
#print axioms JsProof.Test262.ComputedOrder.Expr.evaluate
#print axioms JsProof.Test262.ComputedOrder.identity_key
#print axioms JsProof.Test262.ComputedOrder.distinct_symbols
#print axioms JsProof.Test262.ComputedOrder.Read.take
#print axioms JsProof.Test262.ComputedOrder.Read.sameLine
#print axioms JsProof.Test262.ComputedOrder.Read.number
#print axioms JsProof.Test262.ComputedOrder.Read.text
#print axioms JsProof.Test262.ComputedOrder.Read.prelude
#print axioms JsProof.Test262.ComputedOrder.Read.atom
#print axioms JsProof.Test262.ComputedOrder.Read.plain
#print axioms JsProof.Test262.ComputedOrder.Read.name
#print axioms JsProof.Test262.ComputedOrder.Read.target
#print axioms JsProof.Test262.ComputedOrder.Read.generatorBody
#print axioms JsProof.Test262.ComputedOrder.Read.regularBody
#print axioms JsProof.Test262.ComputedOrder.Read.item
#print axioms JsProof.Test262.ComputedOrder.Read.more
#print axioms JsProof.Test262.ComputedOrder.Read.access
#print axioms JsProof.Test262.ComputedOrder.Read.query
#print axioms JsProof.Test262.ComputedOrder.Read.wanted
#print axioms JsProof.Test262.ComputedOrder.Read.moreKeys
#print axioms JsProof.Test262.ComputedOrder.Read.endAssert
#print axioms JsProof.Test262.ComputedOrder.Read.same
#print axioms JsProof.Test262.ComputedOrder.Read.probe
#print axioms JsProof.Test262.ComputedOrder.Read.observations
#print axioms JsProof.Test262.ComputedOrder.parse
#print axioms JsProof.Test262.ComputedOrder.Frame
#print axioms JsProof.Test262.ComputedOrder.Frame.target
#print axioms JsProof.Test262.ComputedOrder.begin
#print axioms JsProof.Test262.ComputedOrder.store
#print axioms JsProof.Test262.ComputedOrder.Frame.install
#print axioms JsProof.Test262.ComputedOrder.build
#print axioms JsProof.Test262.ComputedOrder.Installed
#print axioms JsProof.Test262.ComputedOrder.Installed.length
#print axioms JsProof.Test262.ComputedOrder.Installed.replay
#print axioms JsProof.Test262.ComputedOrder.build_order
#print axioms JsProof.Test262.ComputedOrder.Query.select
#print axioms JsProof.Test262.ComputedOrder.Query.values
#print axioms JsProof.Test262.ComputedOrder.Query.includes
#print axioms JsProof.Test262.ComputedOrder.Query.ordered
#print axioms JsProof.Test262.ComputedOrder.Query.creation
#print axioms JsProof.Test262.ComputedOrder.Query.symbol_never_enumerated
#print axioms JsProof.Test262.ComputedOrder.Frame.inspect
#print axioms JsProof.Test262.ComputedOrder.Frame.receiver
#print axioms JsProof.Test262.ComputedOrder.Answer
#print axioms JsProof.Test262.ComputedOrder.Probe.expected
#print axioms JsProof.Test262.ComputedOrder.Probe.actual
#print axioms JsProof.Test262.ComputedOrder.validate
#print axioms JsProof.Test262.ComputedOrder.Observed
#print axioms JsProof.Test262.ComputedOrder.Observed.replay
#print axioms JsProof.Test262.ComputedOrder.Observed.every
#print axioms JsProof.Test262.ComputedOrder.validate_all
#print axioms JsProof.Test262.ComputedOrder.execute
#print axioms JsProof.Test262.ComputedOrder.check
#print axioms JsProof.Test262.ComputedOrder.Effects
#print axioms JsProof.Test262.ComputedOrder.check_iff
#print axioms JsProof.Test262.ComputedOrder.Pass
#print axioms JsProof.Test262.ComputedOrder.pass_both
#print axioms JsProof.Test262.ComputedOrder.replay
#print axioms JsProof.Test262.ComputedOrder.Tests.numericFirst
#print axioms JsProof.Test262.ComputedOrder.Tests.symAndPrototype
#print axioms JsProof.Test262.ComputedOrder.Tests.staticOrder
#print axioms JsProof.Test262.ComputedOrder.Tests.dormant
#print axioms JsProof.Test262.ComputedOrder.Tests.orderMismatch
#print axioms JsProof.Test262.ComputedOrder.Tests.symbolsDoNotCoalesce
#print axioms JsProof.Test262.ComputedOrder.Tests.missingIdentity
#print axioms JsProof.Test262.ComputedOrder.Tests.notEnumerable
#print axioms JsProof.Test262.ComputedOrder.Tests.lineAfterReturn
#print axioms JsProof.Test262.ComputedOrder.Tests.wrongThis
#print axioms JsProof.Test262.ComputedOrder.Tests.generatorDoesNotReturnText
#print axioms JsProof.Test262.ComputedOrder.Tests.rejectInjected

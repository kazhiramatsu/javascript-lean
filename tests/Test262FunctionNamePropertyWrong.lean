import Test262FunctionNameProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameProperty.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionNameProperty.lexAll s | none
  let c ← FunctionNameProperty.parse ts
  return FunctionNameProperty.check c

theorem symbol_none : checked r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();var exprs=[['async ()=>{}',false],];function testPropertyDefinition(expr,named){var obj=eval(`({prop: ${expr},'literal': ${expr},'': ${expr},5: ${expr},0.4: ${expr},[Symbol.iterator]: ${expr},[fooSymbol]: ${expr},[emptySymbol]: ${expr},[undefSymbol]: ${expr},[/a/]: ${expr},})`);assert.sameValue(obj.prop.name,named?'named':'prop');assert.sameValue(obj['literal'].name,named?'named':'literal');assert.sameValue(obj[''].name,named?'named':'');assert.sameValue(obj[5].name,named?'named':'5');assert.sameValue(obj[0.4].name,named?'named':'0.4');assert.sameValue(obj[Symbol.iterator].name,named?'named':'[Symbol.iterator]');assert.sameValue(obj[fooSymbol].name,named?'named':'[foo]');assert.sameValue(obj[emptySymbol].name,named?'named':'[]');assert.sameValue(obj[undefSymbol].name,named?'named':'[]');assert.sameValue(obj[/a/].name,named?'named':'/a/');obj={__proto__:function(){}};assert.sameValue(obj.__proto__.name,'');}for(var [expr,named] of exprs){testPropertyDefinition(expr,named);}"# = some false := by kernel_rfl
theorem proto_anon : checked r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();var exprs=[['class alias{}',true],];function testPropertyDefinition(expr,named){var obj=eval(`({prop: ${expr},'literal': ${expr},'': ${expr},5: ${expr},0.4: ${expr},[Symbol.iterator]: ${expr},[fooSymbol]: ${expr},[emptySymbol]: ${expr},[undefSymbol]: ${expr},[/a/]: ${expr},})`);assert.sameValue(obj.prop.name,named?'alias':'prop');assert.sameValue(obj['literal'].name,named?'alias':'literal');assert.sameValue(obj[''].name,named?'alias':'');assert.sameValue(obj[5].name,named?'alias':'5');assert.sameValue(obj[0.4].name,named?'alias':'0.4');assert.sameValue(obj[Symbol.iterator].name,named?'alias':'[Symbol.iterator]');assert.sameValue(obj[fooSymbol].name,named?'alias':'[foo]');assert.sameValue(obj[emptySymbol].name,named?'alias':'[]');assert.sameValue(obj[undefSymbol].name,named?'alias':'');assert.sameValue(obj[/a/].name,named?'alias':'/a/');obj={__proto__:function(){}};assert.sameValue(obj.__proto__.name,'__proto__');}for(var [expr,named] of exprs){testPropertyDefinition(expr,named);}"# = some false := by kernel_rfl
theorem grouped : checked r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();var exprs=[['function*(){}',false],['async function named(){}',true],];function testPropertyDefinition(expr,named){var obj=eval(`({prop: ${expr},'literal': ${expr},'': ${expr},5: ${expr},0.4: ${expr},[Symbol.iterator]: ${expr},[fooSymbol]: ${expr},[emptySymbol]: ${expr},[undefSymbol]: ${expr},[/a/]: ${expr},})`);assert.sameValue(obj.prop.name,named?'named':'prop');assert.sameValue(obj['literal'].name,named?'named':'literal');assert.sameValue(obj[''].name,named?'named':'');assert.sameValue(obj[5].name,named?'named':'5');assert.sameValue(obj[0.4].name,named?'named':'0.4');assert.sameValue(obj[Symbol.iterator].name,named?'named':'[Symbol.iterator]');assert.sameValue(obj[fooSymbol].name,named?'named':'[foo]');assert.sameValue(obj[emptySymbol].name,named?'named':'[]');assert.sameValue(obj[undefSymbol].name,named?'named':'');assert.sameValue(obj[/a/].name,named?'named':'/(?:a)/');obj={__proto__:function(){}};assert.sameValue(obj.__proto__.name,'');}for(var [expr,named] of exprs){testPropertyDefinition(expr,named);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameProperty.Wrong.symbol_none
#print axioms JsProof.Test262.FunctionNameProperty.Wrong.proto_anon
#print axioms JsProof.Test262.FunctionNameProperty.Wrong.grouped

end JsProof.Test262.FunctionNameProperty.Wrong

import Test262FunctionNameMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameMethod.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionNameMethod.lexAll s | none
  let c ← FunctionNameMethod.parse ts
  return FunctionNameMethod.check c

theorem getter_mark : checked r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();function testMethod(prefix,classPrefix='',prototype=false){var param=(prefix=='set'||prefix=='static set')?'v':'';var sep=classPrefix?'':',';var objOrClass=eval(`(${classPrefix}{${prefix} prop(${param}){}${sep}
${prefix} 'literal'(${param}){}${sep}
${prefix} ''(${param}){}${sep}
${prefix} 5(${param}){}${sep}
${prefix} [Symbol.iterator](${param}){}${sep}
${prefix} [fooSymbol](${param}){}${sep}
${prefix} [emptySymbol](${param}){}${sep}
${prefix} [undefSymbol](${param}){}${sep}
${prefix} [/a/](${param}){}${sep}})`);var target=prototype?objOrClass.prototype:objOrClass;function testOne(methodName,expectedName){var f;if(prefix=='get'||prefix=='static get'){f=Object.getOwnPropertyDescriptor(target,methodName).get;expectedName='get:'+expectedName;}else if(prefix=='set'||prefix=='static set'){f=Object.getOwnPropertyDescriptor(target,methodName).set;expectedName='set '+expectedName;}else {f=Object.getOwnPropertyDescriptor(target,methodName).value;}assert.sameValue(f.name,expectedName);}testOne('prop','prop');testOne('literal','literal');testOne('','');testOne(5,'5');testOne(Symbol.iterator,'[Symbol.iterator]');testOne(fooSymbol,'[foo]');testOne(emptySymbol,'[]');testOne(undefSymbol,'');testOne(/a/,'/a/');}testMethod('get');testMethod('static get','class');"# = some false := by kernel_rfl
theorem setter_mark : checked r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();function testMethod(prefix,classPrefix='',prototype=false){var param=(prefix=='set'||prefix=='static set')?'v':'';var sep=classPrefix?'':',';var objOrClass=eval(`(${classPrefix}{${prefix} prop(${param}){}${sep}
${prefix} 'literal'(${param}){}${sep}
${prefix} ''(${param}){}${sep}
${prefix} 5(${param}){}${sep}
${prefix} [Symbol.iterator](${param}){}${sep}
${prefix} [fooSymbol](${param}){}${sep}
${prefix} [emptySymbol](${param}){}${sep}
${prefix} [undefSymbol](${param}){}${sep}
${prefix} [/a/](${param}){}${sep}})`);var target=prototype?objOrClass.prototype:objOrClass;function testOne(methodName,expectedName){var f;if(prefix=='get'||prefix=='static get'){f=Object.getOwnPropertyDescriptor(target,methodName).get;expectedName='get '+expectedName;}else if(prefix=='set'||prefix=='static set'){f=Object.getOwnPropertyDescriptor(target,methodName).set;expectedName=''+expectedName;}else {f=Object.getOwnPropertyDescriptor(target,methodName).value;}assert.sameValue(f.name,expectedName);}testOne('prop','prop');testOne('literal','literal');testOne('','');testOne(5,'5');testOne(Symbol.iterator,'[Symbol.iterator]');testOne(fooSymbol,'[foo]');testOne(emptySymbol,'[]');testOne(undefSymbol,'');testOne(/a/,'/a/');}testMethod('set','class',true);"# = some false := by kernel_rfl
theorem description : checked r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();function testMethod(prefix,classPrefix='',prototype=false){var param=(prefix=='set'||prefix=='static set')?'v':'';var sep=classPrefix?'':',';var objOrClass=eval(`(${classPrefix}{${prefix} prop(${param}){}${sep}
${prefix} 'literal'(${param}){}${sep}
${prefix} ''(${param}){}${sep}
${prefix} 5(${param}){}${sep}
${prefix} [Symbol.iterator](${param}){}${sep}
${prefix} [fooSymbol](${param}){}${sep}
${prefix} [emptySymbol](${param}){}${sep}
${prefix} [undefSymbol](${param}){}${sep}
${prefix} [/a/](${param}){}${sep}})`);var target=prototype?objOrClass.prototype:objOrClass;function testOne(methodName,expectedName){var f;if(prefix=='get'||prefix=='static get'){f=Object.getOwnPropertyDescriptor(target,methodName).get;expectedName='get '+expectedName;}else if(prefix=='set'||prefix=='static set'){f=Object.getOwnPropertyDescriptor(target,methodName).set;expectedName='set '+expectedName;}else {f=Object.getOwnPropertyDescriptor(target,methodName).value;}assert.sameValue(f.name,expectedName);}testOne('prop','prop');testOne('literal','literal');testOne('','');testOne(5,'5');testOne(Symbol.iterator,'[Symbol.iterator]');testOne(fooSymbol,'[foo]');testOne(emptySymbol,'[]');testOne(undefSymbol,'[]');testOne(/a/,'/a/');}testMethod('*');testMethod('static async','class');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameMethod.Wrong.getter_mark
#print axioms JsProof.Test262.FunctionNameMethod.Wrong.setter_mark
#print axioms JsProof.Test262.FunctionNameMethod.Wrong.description

end JsProof.Test262.FunctionNameMethod.Wrong

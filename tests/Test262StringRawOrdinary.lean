import Test262StringRaw
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRaw.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRaw.lexAll s | none
  let c ← StringRaw.parse ts
  return StringRaw.check c

theorem gaps : checked r#"var rawData = {raw: {length: 3, 0: null, 2: 'z', 3: 'no'}};
assert.sameValue(String.raw(rawData, 9), 'null9undefinedz');
"# = some true := by kernel_rfl
theorem single_number : checked r#"var value = String.raw({raw: [3]});
assert.sameValue(value, '3');
"# = some true := by kernel_rfl
theorem zero : checked r#"var savedText = String.raw({raw: {length: 0.75, 0: Symbol('bad')}});
assert.sameValue(savedText,'');
savedText = String.raw({raw:{length:'-32'}});
assert.sameValue(savedText,'');
"# = some true := by kernel_rfl
theorem one_extra : checked r#"var words = {raw: ["A","B"]};
var hidden = {toString: function(){throw new Test262Error();}};
assert.sameValue(String.raw(words,2,hidden),"A2B");
"# = some true := by kernel_rfl
theorem ordered : checked r#"var words = {raw:{length:2,0:{toString(){throw new Test262Error();}},1:Symbol('x')}};
assert.throws(Test262Error,function(){String.raw(words,Symbol());});
"# = some true := by kernel_rfl
theorem first_sub : checked r#"var words = {raw:{length:2,0:'B',1:{toString(){throw new Test262Error();}}}};
assert.throws(TypeError,function(){String.raw(words,Symbol('a'));});
"# = some true := by kernel_rfl
theorem length_first : checked r#"assert.throws(TypeError,function(){String.raw({raw:{length:Symbol(2),0:{toString(){throw new Test262Error();}}}});});
"# = some true := by kernel_rfl
theorem nested : checked r#"assert.throws(TypeError,function(){String.raw(undefined);});
assert.throws(TypeError,function(){String.raw({raw:null});});
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringRaw.Ordinary.gaps
#print axioms JsProof.Test262.StringRaw.Ordinary.single_number
#print axioms JsProof.Test262.StringRaw.Ordinary.zero
#print axioms JsProof.Test262.StringRaw.Ordinary.one_extra
#print axioms JsProof.Test262.StringRaw.Ordinary.ordered
#print axioms JsProof.Test262.StringRaw.Ordinary.first_sub
#print axioms JsProof.Test262.StringRaw.Ordinary.length_first
#print axioms JsProof.Test262.StringRaw.Ordinary.nested

end JsProof.Test262.StringRaw.Ordinary

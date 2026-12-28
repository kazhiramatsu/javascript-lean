import Test262RegExpSubclassReplace
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSubclassReplace.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_split_rest : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](. . .args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_split_spread : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace ](. /* x */..args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_return_line : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return /*\n*/ actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_throw_line : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw\r'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_replace_early : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ called+=1; const actual=super[Symbol.replace](...args); return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_super_alias : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=this[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_wrong_order : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(flags,reStr); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_template : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${searchValue}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_iterator : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples.reverse()){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}" = false := by kernel_rfl

theorem excluded_extra : accepted "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst samples=[[[\"b\",\"yig\"],\"Bxb\",\"z\",\"zxb\"]];\nlet count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;\nassert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}called=2;" = false := by kernel_rfl

end JsProof.Test262.RegExpSubclassReplace.Boundary

#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_split_rest
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_split_spread
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_throw_line
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_replace_early
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_super_alias
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_wrong_order
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_template
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_iterator
#print axioms JsProof.Test262.RegExpSubclassReplace.Boundary.excluded_extra

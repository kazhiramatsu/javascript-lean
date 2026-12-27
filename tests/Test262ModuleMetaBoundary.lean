import Test262ModuleMetaPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleMeta.Boundary

theorem reject_empty : check [⟨"./root.js",r#""#⟩] = false := by kernel_rfl

theorem reject_semi : check [⟨"./root.js",r#";"#⟩] = false := by kernel_rfl

theorem reject_other : check [⟨"./root.js",r#"var x=2; assert.sameValue(x,2);"#⟩] = false := by kernel_rfl

theorem reject_trailing : check [⟨"./root.js",r#"import.meta; oops();"#⟩] = false := by kernel_rfl

theorem reject_shadowObject : check [⟨"./root.js",r#"var Object={}; import.meta;"#⟩] = false := by kernel_rfl

theorem reject_shadowUndefined : check [⟨"./root.js",r#"var undefined=import.meta;"#⟩] = false := by kernel_rfl

theorem reject_shadowAssert : check [⟨"./root.js",r#"var assert={}; import.meta;"#⟩] = false := by kernel_rfl

theorem reject_shadowEval : check [⟨"./root.js",r#"var eval=import.meta;"#⟩] = false := by kernel_rfl

theorem reject_reservedArgument : check [⟨"./root.js",r#"var arguments=import.meta;"#⟩] = false := by kernel_rfl

theorem reject_wrongProperty : check [⟨"./root.js",r#"import.Metadata;"#⟩] = false := by kernel_rfl

theorem reject_computedMeta : check [⟨"./root.js",r#"import['meta'];"#⟩] = false := by kernel_rfl

theorem reject_assignment : check [⟨"./root.js",r#"import.meta=2;"#⟩] = false := by kernel_rfl

theorem reject_unknownEval : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('2');});"#⟩] = false := by kernel_rfl

theorem reject_differentGoal : check [⟨"./root.js",r#"assert.throws(TypeError,function(){eval('import.meta');});"#⟩] = false := by kernel_rfl

theorem reject_badCall : check [⟨"./root.js",r#"assert.throws(TypeError,function(){import.meta(1);});"#⟩] = false := by kernel_rfl

theorem reject_frozenWrite : check [⟨"./root.js",r#"Object.freeze(import.meta); import.meta.foo=5;"#⟩] = false := by kernel_rfl

theorem reject_preventWrite : check [⟨"./root.js",r#"Object.preventExtensions(import.meta);import.meta.x='s';"#⟩] = false := by kernel_rfl

theorem reject_wrongProto : check [⟨"./root.js",r#"var x=import.meta;Object.setPrototypeOf(import.meta,x);"#⟩] = false := by kernel_rfl

theorem reject_badProto : check [⟨"./root.js",r#"var x=1; Object.setPrototypeOf(import.meta,x);"#⟩] = false := by kernel_rfl

theorem reject_sealedDelete : check [⟨"./root.js",r#"import.meta.x=1; Object.seal(import.meta); assert.sameValue(delete import.meta.x,true);"#⟩] = false := by kernel_rfl

theorem reject_functionCut : check [⟨"./root.js",r#"function f(){return
import.meta;} assert.sameValue(f(),import.meta);"#⟩] = false := by kernel_rfl

theorem reject_fakeAssert : check [⟨"./root.js",r#"if(Object.isExtensible(import.meta)){assert.sameValue(3,4);}"#⟩] = false := by kernel_rfl

theorem reject_unsupportedBody : check [⟨"./root.js",r#"function f(){import.meta;unknown();}"#⟩] = false := by kernel_rfl

theorem reject_wrongRef : check [⟨"./root.js",r#"import {missing} from './root.js'; import.meta;"#⟩] = false := by kernel_rfl

theorem reject_echo : check [⟨"./root.js",r#"import.meta;assert.sameValue(unknown,undefined);"#⟩] = false := by kernel_rfl

theorem reject_duplicate : check [⟨"./root.js",r#"var a=import.meta; var a=3;"#⟩] = false := by kernel_rfl

theorem reject_extra : check [⟨"./root.js",r#"import.meta;assert.sameValue(import.meta,import.meta,unknown);"#⟩] = false := by kernel_rfl

theorem reject_eval_dynamic : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('import("./x.js");');});"#⟩] = false := by kernel_rfl

theorem reject_eval_dynamicGrouped : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('import ("./x.js")');});"#⟩] = false := by kernel_rfl

theorem reject_eval_string : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('"export default 5"');});"#⟩] = false := by kernel_rfl

theorem reject_eval_comments : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('/* import a from x */ 3;');});"#⟩] = false := by kernel_rfl

theorem reject_eval_keyword : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('exported = 1;');});"#⟩] = false := by kernel_rfl

theorem reject_eval_unknownTail : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('import x from "a"; `x`');});"#⟩] = false := by kernel_rfl

theorem reject_eval_otherName : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('(x).import;');});"#⟩] = false := by kernel_rfl

theorem reject_eval_badText : check [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('import x from "x"; /*');});"#⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleMeta.Boundary

#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_empty
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_semi
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_other
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_trailing
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_shadowObject
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_shadowUndefined
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_shadowAssert
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_shadowEval
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_reservedArgument
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_wrongProperty
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_computedMeta
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_assignment
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_unknownEval
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_differentGoal
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_badCall
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_frozenWrite
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_preventWrite
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_wrongProto
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_badProto
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_sealedDelete
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_functionCut
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_fakeAssert
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_unsupportedBody
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_wrongRef
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_echo
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_duplicate
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_extra
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_dynamic
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_dynamicGrouped
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_string
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_comments
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_keyword
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_unknownTail
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_otherName
#print axioms JsProof.Test262.ModuleMeta.Boundary.reject_eval_badText

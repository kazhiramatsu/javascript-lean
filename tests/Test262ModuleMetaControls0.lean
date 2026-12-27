import Test262ModuleMetaPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleMeta.Controls

theorem metaReuse : probe [⟨"./root.js",r#"var prior=import.meta; assert.sameValue(import.meta,prior);"#⟩] = some true := by kernel_rfl

theorem metaReuseWrong : probe [⟨"./root.js",r#"var prior=import.meta; assert.sameValue(import.meta,null);"#⟩] = some false := by kernel_rfl

theorem metaInline : probe [⟨"./root.js",r#"var a=function(){return import.meta;}(); assert.sameValue(a,import.meta);"#⟩] = some true := by kernel_rfl

theorem metaInlineWrong : probe [⟨"./root.js",r#"var a=function(){return import.meta;}(); assert.sameValue(a,undefined);"#⟩] = some false := by kernel_rfl

theorem metaType : probe [⟨"./root.js",r#"assert.sameValue(typeof import.meta,'object');"#⟩] = some true := by kernel_rfl

theorem metaTypeWrong : probe [⟨"./root.js",r#"assert.sameValue(typeof import.meta,'function');"#⟩] = some false := by kernel_rfl

theorem metaRoot : probe [⟨"./root.js",r#"assert.sameValue(Object.getPrototypeOf(import.meta),null);"#⟩] = some true := by kernel_rfl

theorem metaRootWrong : probe [⟨"./root.js",r#"assert.sameValue(Object.getPrototypeOf(import.meta),undefined);"#⟩] = some false := by kernel_rfl

theorem metaKey : probe [⟨"./root.js",r#"import.meta.x='new'; assert.sameValue(import.meta.x,'new');"#⟩] = some true := by kernel_rfl

theorem metaKeyWrong : probe [⟨"./root.js",r#"import.meta.x='new'; assert.sameValue(import.meta.x,'prior');"#⟩] = some false := by kernel_rfl

theorem metaOwnProto : probe [⟨"./root.js",r#"import.meta.__proto__=12; assert.sameValue(import.meta.__proto__,12);"#⟩] = some true := by kernel_rfl

theorem metaOwnProtoWrong : probe [⟨"./root.js",r#"import.meta.__proto__=12; assert.sameValue(import.meta.__proto__,undefined);"#⟩] = some false := by kernel_rfl

theorem metaProtoUnchanged : probe [⟨"./root.js",r#"import.meta.__proto__=12; assert.sameValue(Object.getPrototypeOf(import.meta),null);"#⟩] = some true := by kernel_rfl

theorem metaProtoUnchangedWrong : probe [⟨"./root.js",r#"import.meta.__proto__=12; assert.sameValue(Object.getPrototypeOf(import.meta),12);"#⟩] = some false := by kernel_rfl

theorem metaDelete : probe [⟨"./root.js",r#"import.meta.x=7; assert.sameValue(delete import.meta.x,true);"#⟩] = some true := by kernel_rfl

theorem metaDeleteWrong : probe [⟨"./root.js",r#"import.meta.x=7; assert.sameValue(delete import.meta.x,false);"#⟩] = some false := by kernel_rfl

theorem metaRemoveGone : probe [⟨"./root.js",r#"import.meta.x=0; assert.sameValue(delete import.meta.x,true); assert.sameValue(Object.getOwnPropertyDescriptor(import.meta,'x'),undefined);"#⟩] = some true := by kernel_rfl

theorem metaRemoveGoneWrong : probe [⟨"./root.js",r#"import.meta.x=0; assert.sameValue(delete import.meta.x,true); assert.sameValue(Object.getOwnPropertyDescriptor(import.meta,'x'),null);"#⟩] = some false := by kernel_rfl

theorem metaPrototype : probe [⟨"./root.js",r#"var p={}; Object.setPrototypeOf(import.meta,p); assert.sameValue(Object.getPrototypeOf(import.meta),p);"#⟩] = some true := by kernel_rfl

theorem metaPrototypeWrong : probe [⟨"./root.js",r#"var p={}; Object.setPrototypeOf(import.meta,p); assert.sameValue(Object.getPrototypeOf(import.meta),null);"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleMeta.Controls

#print axioms JsProof.Test262.ModuleMeta.Controls.metaReuse
#print axioms JsProof.Test262.ModuleMeta.Controls.metaReuseWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaInline
#print axioms JsProof.Test262.ModuleMeta.Controls.metaInlineWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaType
#print axioms JsProof.Test262.ModuleMeta.Controls.metaTypeWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaRoot
#print axioms JsProof.Test262.ModuleMeta.Controls.metaRootWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaKey
#print axioms JsProof.Test262.ModuleMeta.Controls.metaKeyWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaOwnProto
#print axioms JsProof.Test262.ModuleMeta.Controls.metaOwnProtoWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaProtoUnchanged
#print axioms JsProof.Test262.ModuleMeta.Controls.metaProtoUnchangedWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaDelete
#print axioms JsProof.Test262.ModuleMeta.Controls.metaDeleteWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaRemoveGone
#print axioms JsProof.Test262.ModuleMeta.Controls.metaRemoveGoneWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaPrototype
#print axioms JsProof.Test262.ModuleMeta.Controls.metaPrototypeWrong

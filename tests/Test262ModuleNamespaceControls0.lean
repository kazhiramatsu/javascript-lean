import Test262ModuleNamespaceProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleNamespace.Controls

theorem exportSnapshot : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; var old=Object.getOwnPropertyDescriptor(ns,'x'); x=2; assert.sameValue(old.value,1);"#⟩] = some true := by kernel_rfl

theorem exportSnapshotWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; var old=Object.getOwnPropertyDescriptor(ns,'x'); x=2; assert.sameValue(old.value,2);"#⟩] = some false := by kernel_rfl

theorem exportLive : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; var old=Object.getOwnPropertyDescriptor(ns,'x'); x=2; assert.sameValue(ns.x,2);"#⟩] = some true := by kernel_rfl

theorem exportLiveWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; var old=Object.getOwnPropertyDescriptor(ns,'x'); x=2; assert.sameValue(ns.x,1);"#⟩] = some false := by kernel_rfl

theorem protoMissing : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(ns.__proto__,undefined);"#⟩] = some true := by kernel_rfl

theorem protoMissingWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(ns.__proto__,null);"#⟩] = some false := by kernel_rfl

theorem protoExport : probe [⟨"./root.js",r#"import * as ns from './root.js'; export var __proto__=31; assert.sameValue(ns.__proto__,31);"#⟩] = some true := by kernel_rfl

theorem protoExportWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export var __proto__=31; assert.sameValue(ns.__proto__,undefined);"#⟩] = some false := by kernel_rfl

theorem nullProto : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Object.getPrototypeOf(ns),null);"#⟩] = some true := by kernel_rfl

theorem nullProtoWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Object.getPrototypeOf(ns),undefined);"#⟩] = some false := by kernel_rfl

theorem namespaceInstance : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(ns instanceof Object,false);"#⟩] = some true := by kernel_rfl

theorem namespaceInstanceWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(ns instanceof Object,true);"#⟩] = some false := by kernel_rfl

theorem tagString : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(ns[Symbol.toStringTag],'Module');"#⟩] = some true := by kernel_rfl

theorem tagStringWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(ns[Symbol.toStringTag],'module');"#⟩] = some false := by kernel_rfl

theorem tagWritable : probe [⟨"./root.js",r#"import * as ns from './root.js'; var d=Reflect.getOwnPropertyDescriptor(ns,Symbol.toStringTag); assert.sameValue(d.writable,false);"#⟩] = some true := by kernel_rfl

theorem tagWritableWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; var d=Reflect.getOwnPropertyDescriptor(ns,Symbol.toStringTag); assert.sameValue(d.writable,true);"#⟩] = some false := by kernel_rfl

theorem tagMembership : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Symbol.toStringTag in ns,true);"#⟩] = some true := by kernel_rfl

theorem tagMembershipWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Symbol.toStringTag in ns,false);"#⟩] = some false := by kernel_rfl

theorem otherSymbol : probe [⟨"./root.js",r#"import * as ns from './root.js'; var t=Symbol('Symbol.toStringTag'); assert.sameValue(Reflect.has(ns,t),false);"#⟩] = some true := by kernel_rfl

theorem otherSymbolWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; var t=Symbol('Symbol.toStringTag'); assert.sameValue(Reflect.has(ns,t),true);"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleNamespace.Controls

#print axioms JsProof.Test262.ModuleNamespace.Controls.exportSnapshot
#print axioms JsProof.Test262.ModuleNamespace.Controls.exportSnapshotWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.exportLive
#print axioms JsProof.Test262.ModuleNamespace.Controls.exportLiveWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.protoMissing
#print axioms JsProof.Test262.ModuleNamespace.Controls.protoMissingWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.protoExport
#print axioms JsProof.Test262.ModuleNamespace.Controls.protoExportWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.nullProto
#print axioms JsProof.Test262.ModuleNamespace.Controls.nullProtoWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.namespaceInstance
#print axioms JsProof.Test262.ModuleNamespace.Controls.namespaceInstanceWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.tagString
#print axioms JsProof.Test262.ModuleNamespace.Controls.tagStringWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.tagWritable
#print axioms JsProof.Test262.ModuleNamespace.Controls.tagWritableWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.tagMembership
#print axioms JsProof.Test262.ModuleNamespace.Controls.tagMembershipWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.otherSymbol
#print axioms JsProof.Test262.ModuleNamespace.Controls.otherSymbolWrong

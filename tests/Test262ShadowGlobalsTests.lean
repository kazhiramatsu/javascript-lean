import Test262ShadowGlobalsHost
import Test262ShadowGlobals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowGlobals.Tests

open JsProof.Values


def inspect (mode : Nat) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : inspect 0 "assert.sameValue(0,0);" = none := by kernel_rfl

example : missed ({properties := [(.string [99],.data .undef false false false)]}) [99] = true := by kernel_rfl
example : inspect 0 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();let properties=[\"globalThis\",\"Infinity\",\"NaN\",\"undefined\",\"eval\",\"isFinite\",\"isNaN\",\"parseFloat\",\"parseInt\",\"decodeURI\",\"decodeURIComponent\",\"encodeURI\",\"encodeURIComponent\",\"AggregateError\",\"Array\",\"ArrayBuffer\",\"BigInt\",\"BigInt64Array\",\"BigUint64Array\",\"Boolean\",\"DataView\",\"Date\",\"Error\",\"EvalError\",\"FinalizationRegistry\",\"Float16Array\",\"Float32Array\",\"Float64Array\",\"Function\",\"Int8Array\",\"Int16Array\",\"Int32Array\",\"Map\",\"Number\",\"Object\",\"Promise\",\"Proxy\",\"RangeError\",\"ReferenceError\",\"RegExp\",\"Set\",\"SharedArrayBuffer\",\"String\",\"Symbol\",\"SyntaxError\",\"TypeError\",\"Uint8Array\",\"Uint8ClampedArray\",\"Uint16Array\",\"Uint32Array\",\"URIError\",\"WeakMap\",\"WeakRef\",\"WeakSet\",\"Atomics\",\"JSON\",\"Math\",\"Reflect\",];properties=properties.filter(name=>{return name in globalThis;});const available=properties.filter(name=>{return r.evaluate(`Object.prototype.hasOwnProperty.call(globalThis, '${name}')`);});assert.compareArray(properties,available);" = some true := by kernel_rfl
example : inspect 0 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();let properties=[\"globalThis\",\"Infinity\",\"NaN\",\"undefined\",\"eval\",\"isFinite\",\"isNaN\",\"parseFloat\",\"parseInt\",\"decodeURI\",\"decodeURIComponent\",\"encodeURI\",\"encodeURIComponent\",\"AggregateError\",\"Array\",\"ArrayBuffer\",\"BigInt\",\"BigInt64Array\",\"BigUint64Array\",\"Boolean\",\"DataView\",\"Date\",\"Error\",\"EvalError\",\"FinalizationRegistry\",\"Float16Array\",\"Float32Array\",\"Float64Array\",\"Function\",\"Int8Array\",\"Int16Array\",\"Int32Array\",\"Map\",\"Number\",\"Object\",\"Promise\",\"Proxy\",\"RangeError\",\"ReferenceError\",\"RegExp\",\"Set\",\"SharedArrayBuffer\",\"String\",\"Symbol\",\"SyntaxError\",\"TypeError\",\"Uint8Array\",\"Uint8ClampedArray\",\"Uint16Array\",\"Uint32Array\",\"URIError\",\"WeakMap\",\"WeakRef\",\"WeakSet\",\"Atomics\",\"JSON\",\"Math\",\"Reflect\",];properties=properties.filter(name=>{return name in globalThis;});const available=properties.filter(name=>{return r.evaluate(`Object.prototype.hasOwnProperty.call(globalThis, '${name+'x'}')`);});assert.compareArray(properties,available);" = none := by kernel_rfl
example : inspect 1 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();const anyMissed=r.evaluate(`const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const entries=Object.entries(Object.getOwnPropertyDescriptors(globalThis));const missed=entries.filter(entry=>entry[1].configurable===false).map(([name])=>name).filter(name=>!esNonConfigValues.includes(name)).join(\", \");missed;`);assert.sameValue(anyMissed,\"\",\"miss\");const result=r.evaluate(`const ObjectKeys=Object.keys;const hasOwn=Object.prototype.hasOwnProperty;const savedGlobal=globalThis;const names=Object.keys(Object.getOwnPropertyDescriptors(globalThis));const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const remainingNames=names.filter(name=>{if(esNonConfigValues.includes(name)){return false;}if(name!==\"globalThis\"){delete globalThis[name];return hasOwn.call(globalThis,name);}});delete globalThis[\"globalThis\"];if(hasOwn.call(savedGlobal,\"globalThis\")){remainingNames.push(\"globalThis\");}const failedDelete=remainingNames.join(\", \");failedDelete;`);assert.sameValue(result,\"\",\"delete\");" = some true := by kernel_rfl
example : inspect 1 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();const anyMissed=r.evaluate(`const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const entries=Object.entries(Object.getOwnPropertyDescriptors(globalThis));const missed=entries.filter(entry=>entry[1].configurable===false).map(([name])=>name).filter(name=>!esNonConfigValues.includes(name)).join(\", \");missed;`);assert.sameValue(anyMissed,\"\",\"miss\");const result=r.evaluate(`const ObjectKeys=Object.keys;const hasOwn=Object.prototype.hasOwnProperty;const savedGlobal=globalThis;const names=Object.keys(Object.getOwnPropertyDescriptors(globalThis));const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const remainingNames=names.filter(name=>{if(esNonConfigValues.includes(name)){return false;}if(name!=\"globalThis\"){delete globalThis[name];return hasOwn.call(globalThis,name);}});delete globalThis[\"globalThis\"];if(hasOwn.call(savedGlobal,\"globalThis\")){remainingNames.push(\"globalThis\");}const failedDelete=remainingNames.join(\", \");failedDelete;`);assert.sameValue(result,\"\",\"delete\");" = none := by kernel_rfl
example : inspect 1 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();const anyMissed=r.evaluate(`const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const entries=Object.entries(Object.getOwnPropertyDescriptors(globalThis));const missed=entries.filter(entry=>entry[1].configurable===false).map(([name])=>name).filter(name=>!esNonConfigValues.includes(name)).join(\", \");missed;`);assert.sameValue(anyMissed,\"\",\"miss\");const result=r.evaluate(`const ObjectKeys=Object.keys;const hasOwn=Object.prototype.hasOwnProperty;const savedGlobal=globalThis;const names=Object.keys(Object.getOwnPropertyDescriptors(globalThis));const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const remainingNames=names.filter(name=>{if(esNonConfigValues.includes(name)){return false;}if(name!==\"globalThis\"){delete globalThis[name];return\nhasOwn.call(globalThis,name);}});delete globalThis[\"globalThis\"];if(hasOwn.call(savedGlobal,\"globalThis\")){remainingNames.push(\"globalThis\");}const failedDelete=remainingNames.join(\", \");failedDelete;`);assert.sameValue(result,\"\",\"delete\");" = none := by kernel_rfl
example : inspect 1 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();const anyMissed=r.evaluate(`const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const entries=Object.entries(Object.getOwnPropertyDescriptors(globalThis));const missed=entries.filter(entry=>entry[1].configurable===false).map(([name])=>name).filter(name=>!esNonConfigValues.includes(name)).join(\", \");missed;`);assert.sameValue(anyMissed,\"\",\"miss\");const result=r.evaluate(`const ObjectKeys=Object.keys;const hasOwn=Object.prototype.hasOwnProperty;const savedGlobal=globalThis;const names=Object.keys(Object.getOwnPropertyDescriptors(globalThis));const esNonConfigValues=[\"undefined\",\"Infinity\",\"NaN\"];const remainingNames=names.filter(name=>{if(esNonConfigValues.includes(name)){return false;}if(name!==\"globalThis\"){delete globalThis[name];return hasOwn.call(globalThis,name);}});delete globalThis[\"globalThis\"];if(hasOwn.call(savedGlobal,\"globalThis\")){remainingNames.push(\"globalThis\");}const failedDelete=remainingNames.join(\", \");failedDelete;`);assert.sameValue(result,\"globalThis\",\"delete\");" = some false := by kernel_rfl
example : inspect 2 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();assert.sameValue(r.evaluate(`Object.getPrototypeOf(globalThis)===Object.prototype`),true,\"result 0\");assert.sameValue(r.evaluate(`Object.isExtensible(globalThis)`),true,\"result 1\");assert.sameValue(r.evaluate(`globalThis.constructor===Object`),true,\"result 2\");assert.sameValue(r.evaluate(`let result;try{globalThis.__proto__={x:2};result=true;}catch(e){result=false;}result;`),true,\"result 3\");assert.sameValue(r.evaluate(`Reflect.set(globalThis,\"__proto__\",{x:1})&&Reflect.setPrototypeOf(globalThis.__proto__,{x:2});`),true,\"result 4\");" = some true := by kernel_rfl
example : inspect 2 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();assert.sameValue(r.evaluate(`Object.getPrototypeOf(globalThis)===Object.prototype`),true,\"result 0\");assert.sameValue(r.evaluate(`Object.isExtensible(globalThis)`),true,\"result 1\");assert.sameValue(r.evaluate(`globalThis.constructor===Object`),true,\"result 2\");assert.sameValue(r.evaluate(`let result;try{globalThis.__proto__={x:2};result=true;}catch(e){result=false;}result;`),false,\"result 3\");assert.sameValue(r.evaluate(`Reflect.set(globalThis,\"__proto__\",{x:1})&&Reflect.setPrototypeOf(globalThis.__proto__,{x:2});`),true,\"result 4\");" = some false := by kernel_rfl
example : inspect 1 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();assert.sameValue(r.evaluate(`Object.getPrototypeOf(globalThis)===Object.prototype`),true,\"result 0\");assert.sameValue(r.evaluate(`Object.isExtensible(globalThis)`),true,\"result 1\");assert.sameValue(r.evaluate(`globalThis.constructor===Object`),true,\"result 2\");assert.sameValue(r.evaluate(`let result;try{globalThis.__proto__={x:2};result=true;}catch(e){result=false;}result;`),true,\"result 3\");assert.sameValue(r.evaluate(`Reflect.set(globalThis,\"__proto__\",{x:1})&&Reflect.setPrototypeOf(globalThis.__proto__,{x:2});`),true,\"result 4\");" = some false := by kernel_rfl
example : inspect 2 "assert.sameValue(typeof ShadowRealm.prototype.evaluate,\"function\",\"capability\");const r=new ShadowRealm();assert.sameValue(r.evaluate(`Object.getPrototypeOf(globalThis)===Object.prototype`),true,\"result 0\");assert.sameValue(r.evaluate(`Object.isExtensible(globalThis)`),true,\"result 1\");assert.sameValue(r.evaluate(`globalThis.constructor===Object`),true,\"result 2\");assert.sameValue(r.evaluate(`let result;try{globalThis.__proto__={x:2};result=true;}catch(e){result=false;}result;`),true,\"result 3\");assert.sameValue(r.evaluate(`Reflect.set(globalThis,\"__proto__\",{x:1})&&Reflect.setPrototypeOf(globalThis,{x:2});`),true,\"result 4\");" = none := by kernel_rfl

end JsProof.Test262.ShadowGlobals.Tests

#print axioms JsProof.Test262.ShadowGlobals.free
#print axioms JsProof.Test262.ShadowGlobals.early
#print axioms JsProof.Test262.ShadowGlobals.Policy
#print axioms JsProof.Test262.ShadowGlobals.missed
#print axioms JsProof.Test262.ShadowGlobals.first_filter
#print axioms JsProof.Test262.ShadowGlobals.order
#print axioms JsProof.Test262.ShadowGlobals.Clears
#print axioms JsProof.Test262.ShadowGlobals.free_order
#print axioms JsProof.Test262.ShadowGlobals.clear_one
#print axioms JsProof.Test262.ShadowGlobals.clears
#print axioms JsProof.Test262.ShadowGlobals.member_or_fresh
#print axioms JsProof.Test262.ShadowGlobals.Clears.finalState
#print axioms JsProof.Test262.ShadowGlobals.config_result
#print axioms JsProof.Test262.ShadowGlobals.catalogue
#print axioms JsProof.Test262.ShadowGlobals.headText
#print axioms JsProof.Test262.ShadowGlobals.endText
#print axioms JsProof.Test262.ShadowGlobals.quotedName
#print axioms JsProof.Test262.ShadowGlobals.quoted_names
#print axioms JsProof.Test262.ShadowGlobals.splice
#print axioms JsProof.Test262.ShadowGlobals.own
#print axioms JsProof.Test262.ShadowGlobals.Retains
#print axioms JsProof.Test262.ShadowGlobals.filters
#print axioms JsProof.Test262.ShadowGlobals.lost_head
#print axioms JsProof.Test262.ShadowGlobals.Bindings
#print axioms JsProof.Test262.ShadowGlobals.attributes
#print axioms JsProof.Test262.ShadowGlobals.install
#print axioms JsProof.Test262.ShadowGlobals.installed
#print axioms JsProof.Test262.ShadowGlobals.conforming
#print axioms JsProof.Test262.ShadowGlobals.comparison
#print axioms JsProof.Test262.ShadowGlobals.Realm
#print axioms JsProof.Test262.ShadowGlobals.objectProto
#print axioms JsProof.Test262.ShadowGlobals.global
#print axioms JsProof.Test262.ShadowGlobals.initial
#print axioms JsProof.Test262.ShadowGlobals.child
#print axioms JsProof.Test262.ShadowGlobals.access
#print axioms JsProof.Test262.ShadowGlobals.atReceiver
#print axioms JsProof.Test262.ShadowGlobals.assign
#print axioms JsProof.Test262.ShadowGlobals.observations
#print axioms JsProof.Test262.ShadowGlobals.first
#print axioms JsProof.Test262.ShadowGlobals.second
#print axioms JsProof.Test262.ShadowGlobals.third
#print axioms JsProof.Test262.ShadowGlobals.Writes
#print axioms JsProof.Test262.ShadowGlobals.writes
#print axioms JsProof.Test262.ShadowGlobals.Scenario
#print axioms JsProof.Test262.ShadowGlobals.Program
#print axioms JsProof.Test262.ShadowGlobals.matchesHost
#print axioms JsProof.Test262.ShadowGlobals.approved
#print axioms JsProof.Test262.ShadowGlobals.Availability
#print axioms JsProof.Test262.ShadowGlobals.Configurable
#print axioms JsProof.Test262.ShadowGlobals.configurable
#print axioms JsProof.Test262.ShadowGlobals.Ordinary
#print axioms JsProof.Test262.ShadowGlobals.Probes
#print axioms JsProof.Test262.ShadowGlobals.probes_iff
#print axioms JsProof.Test262.ShadowGlobals.Observed
#print axioms JsProof.Test262.ShadowGlobals.approved_iff
#print axioms JsProof.Test262.ShadowGlobals.lex
#print axioms JsProof.Test262.ShadowGlobals.available
#print axioms JsProof.Test262.ShadowGlobals.different
#print axioms JsProof.Test262.ShadowGlobals.part
#print axioms JsProof.Test262.ShadowGlobals.scan
#print axioms JsProof.Test262.ShadowGlobals.bodyAfter
#print axioms JsProof.Test262.ShadowGlobals.excluded
#print axioms JsProof.Test262.ShadowGlobals.descriptors
#print axioms JsProof.Test262.ShadowGlobals.joined
#print axioms JsProof.Test262.ShadowGlobals.firstPass
#print axioms JsProof.Test262.ShadowGlobals.deletePass
#print axioms JsProof.Test262.ShadowGlobals.config
#print axioms JsProof.Test262.ShadowGlobals.status
#print axioms JsProof.Test262.ShadowGlobals.ordinary
#print axioms JsProof.Test262.ShadowGlobals.parse
#print axioms JsProof.Test262.ShadowGlobals.Pass
#print axioms JsProof.Test262.ShadowGlobals.verified
#print axioms JsProof.Test262.ShadowGlobals.Pass.replay
#print axioms JsProof.Test262.ShadowGlobals.withThis
#print axioms JsProof.Test262.ShadowGlobals.probe
#print axioms JsProof.Test262.ShadowGlobals.host_global
#print axioms JsProof.Test262.ShadowGlobals.host_choices
#print axioms JsProof.Test262.ShadowGlobals.observed_choices

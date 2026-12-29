import Test262ModuleSourceAwait
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceAwait.Control

theorem parents : Pass
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] :=
  sound (by kernel_rfl)

theorem messages : Pass
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object','type');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null,'parent');const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] :=
  sound (by kernel_rfl)

theorem localAlias : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const item=Object.getPrototypeOf(item);assert.notSameValue(item,null);const base=Object.getPrototypeOf(item);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem mismatch : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(item);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem wrongKind : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'function');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem wrongMessage : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object',f());const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem ordinary : check
    [⟨"./a.js","asyncTest(async function(){const item=await import('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem unknown : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem differentBase : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,Object.prototype);});"⟩] = false := by kernel_rfl

theorem distinct : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.sameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem multiple : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem split : check
    [⟨"./a.js","asyncTest(async\nfunction(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem missing : check
    [⟨"./a.js","asyncTest(async function(){const item=import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩] = false := by kernel_rfl

theorem unused : check
    [⟨"./a.js","asyncTest(async function(){const item=await import.source('<module source>');assert.sameValue(typeof item,'object');const mid=Object.getPrototypeOf(item);assert.notSameValue(mid,null);const base=Object.getPrototypeOf(mid);assert.sameValue(base,$262.AbstractModuleSource.prototype);});"⟩,⟨"./b.js",""⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleSourceAwait.Control

#print axioms JsProof.Test262.ModuleSourceAwait.Read.decoded
#print axioms JsProof.Test262.ModuleSourceAwait.scheduled
#print axioms JsProof.Test262.ModuleSourceAwait.sound
#print axioms JsProof.Test262.ModuleSourceAwait.Control.parents
#print axioms JsProof.Test262.ModuleSourceAwait.Control.messages
#print axioms JsProof.Test262.ModuleSourceAwait.Control.localAlias
#print axioms JsProof.Test262.ModuleSourceAwait.Control.mismatch
#print axioms JsProof.Test262.ModuleSourceAwait.Control.wrongKind
#print axioms JsProof.Test262.ModuleSourceAwait.Control.wrongMessage
#print axioms JsProof.Test262.ModuleSourceAwait.Control.ordinary
#print axioms JsProof.Test262.ModuleSourceAwait.Control.unknown
#print axioms JsProof.Test262.ModuleSourceAwait.Control.differentBase
#print axioms JsProof.Test262.ModuleSourceAwait.Control.distinct
#print axioms JsProof.Test262.ModuleSourceAwait.Control.multiple
#print axioms JsProof.Test262.ModuleSourceAwait.Control.split
#print axioms JsProof.Test262.ModuleSourceAwait.Control.missing
#print axioms JsProof.Test262.ModuleSourceAwait.Control.unused

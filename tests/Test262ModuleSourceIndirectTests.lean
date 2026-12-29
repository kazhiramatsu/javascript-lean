import Test262ModuleSourceIndirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceIndirect.Control

theorem singleLeaf : Pass
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] :=
  sound (by kernel_rfl)

theorem throwing : Pass
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","throw new TypeError();"⟩] :=
  sound (by kernel_rfl)

theorem noBody : Pass
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js",""⟩] :=
  sound (by kernel_rfl)

theorem direct : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

theorem wrongCtor : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(TypeError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

theorem incorrectSecond : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import.source('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

theorem differentDependency : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './m.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

theorem missing : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./m.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

theorem callable : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()\n=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

theorem nonImport : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

theorem notValid : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","1++;"⟩] = false := by kernel_rfl

theorem notKnown : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","!!!!"⟩] = false := by kernel_rfl

theorem extraFile : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩,⟨"./b.js",""⟩] = false := by kernel_rfl

theorem extraEdge : check
    [⟨"./a.js","asyncTest(async function(){await assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","import './s.js';"⟩] = false := by kernel_rfl

theorem noAwait : check
    [⟨"./a.js","asyncTest(async function(){assert.throwsAsync(SyntaxError,()=>import.source('./z.js'));await assert.throwsAsync(SyntaxError,()=>import('./x.js'));});"⟩,
     ⟨"./x.js","import source item from './z.js';"⟩,⟨"./z.js","export const value=13;"⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleSourceIndirect.Control

#print axioms JsProof.Test262.ModuleSourceThrows.runs
#print axioms JsProof.Test262.ModuleSourceThrows.Runs.unique
#print axioms JsProof.Test262.ModuleSourceThrows.all_timings
#print axioms JsProof.Test262.ModuleSourceIndirect.Read.decoded
#print axioms JsProof.Test262.ModuleSourceIndirect.blocked
#print axioms JsProof.Test262.ModuleSourceIndirect.sound
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.singleLeaf
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.throwing
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.noBody
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.direct
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.wrongCtor
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.incorrectSecond
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.differentDependency
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.missing
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.callable
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.nonImport
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.notValid
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.notKnown
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.extraFile
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.extraEdge
#print axioms JsProof.Test262.ModuleSourceIndirect.Control.noAwait

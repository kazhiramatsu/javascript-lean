import Test262ModuleSourceRefusal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRefusal.Control

private def entryText := "function denied(testName){return import(testName).then(()=>{throw new Test262Error(`${testName}: fulfilled`);},e=>{if(e instanceof SyntaxError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./a.js');await denied('./c.js');});"

private def gateText := "import {hole} from './gate.js';"

private def secondText := "import './gate.js';import source source from '<do not resolve>';import source from from '<do not resolve>';"

private def firstText := "import './gate.js';import source from '<do not resolve>';import from from '<do not resolve>';"

private def thirdText := "import './gate.js';import\nsource\ny from '<do not resolve>';"

theorem ordinary : Pass
    [⟨"./main.js","function denied(testName){return import(testName).then(()=>{throw new Test262Error(`${testName}: fulfilled`);},e=>{if(e instanceof SyntaxError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./a.js');await denied('./c.js');});"⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] :=
  sound (by kernel_rfl)

theorem unicode : Pass
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js","import './gate.js';import  source  y from '<do not resolve>';"⟩] :=
  sound (by kernel_rfl)

theorem comments : Pass
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js","import './gate.js';import/*\n*/source/*\n*/y from '<do not resolve>';"⟩] :=
  sound (by kernel_rfl)

theorem noLine : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js","import './gate.js';import source y from '<do not resolve>';"⟩] = false := by kernel_rfl

theorem misspelt : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js","import './gate.js';import\nsource\ny of '<do not resolve>';"⟩] = false := by kernel_rfl

theorem missingGate : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js","export const hole=42;"⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem foreign : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js","import {hole} from './other.js';"⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem duplicate : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js","import './gate.js';import source source from '<do not resolve>';import source source from '<do not resolve>';"⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem otherPhase : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js","import './gate.js';import source from '<do not resolve>';import from from '<do not resolve>';"⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem ordinaryPhase : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js","import './gate.js';import source source from '<do not resolve>';import source from from '<do not resolve>';"⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem differentHost : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js","import './gate.js';import source from '<module source>';import from from '<do not resolve>';"⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem unexpected : check
    [⟨"./main.js","function denied(testName){return import(testName).then(()=>{throw new Test262Error(`${testName}: fulfilled`);},e=>{if(e instanceof TypeError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./a.js');await denied('./c.js');});"⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem asi : check
    [⟨"./main.js","function denied(testName){return\nimport(testName).then(()=>{throw new Test262Error(`${testName}: fulfilled`);},e=>{if(e instanceof SyntaxError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./a.js');await denied('./c.js');});"⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem swallowed : check
    [⟨"./main.js","function denied(testName){return import(testName).then(()=>{throw\nnew Test262Error(`${testName}: fulfilled`);},e=>{if(e instanceof SyntaxError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./a.js');await denied('./c.js');});"⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem unrelated : check
    [⟨"./main.js","function denied(testName){return import(testName).then(()=>{throw new Test262Error(`${foreign}: fulfilled`);},e=>{if(e instanceof SyntaxError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./a.js');await denied('./c.js');});"⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem reordered : check
    [⟨"./main.js","function denied(testName){return import(testName).then(()=>{throw new Test262Error(`${testName}: fulfilled`);},e=>{if(e instanceof SyntaxError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./b.js');await denied('./c.js');});"⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem noThrow : check
    [⟨"./main.js","function denied(testName){return import(testName).then(()=>{new Test262Error(`${testName}: fulfilled`);},e=>{if(e instanceof SyntaxError){throw new Test262Error(`${testName}: syntax`);}});}asyncTest(async function(){await denied('./b.js');await denied('./a.js');await denied('./c.js');});"⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js",thirdText⟩] = false := by kernel_rfl

theorem unknown : check
    [⟨"./main.js",entryText⟩,
     ⟨"./gate.js",gateText⟩,
     ⟨"./a.js",secondText⟩,
     ⟨"./b.js",firstText⟩,
     ⟨"./c.js","import './gate.js';import\nsource\ny from '<do not resolve>';extra();"⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleSourceRefusal.Control

#print axioms JsProof.Test262.ModuleSourceRefusal.Lex.scanned
#print axioms JsProof.Test262.ModuleSourceRefusal.Lex.Scanned.unique
#print axioms JsProof.Test262.ModuleSourceRefusal.Read.decoded
#print axioms JsProof.Test262.ModuleSourceRefusal.checked
#print axioms JsProof.Test262.ModuleSourceRefusal.order
#print axioms JsProof.Test262.ModuleSourceRefusal.preempt
#print axioms JsProof.Test262.ModuleSourceRefusal.allowed_iff
#print axioms JsProof.Test262.ModuleSourceRefusal.Queue.steps
#print axioms JsProof.Test262.ModuleSourceRefusal.Queue.Steps.unique
#print axioms JsProof.Test262.ModuleSourceRefusal.Queue.succeeds
#print axioms JsProof.Test262.ModuleSourceRefusal.decoded
#print axioms JsProof.Test262.ModuleSourceRefusal.fails
#print axioms JsProof.Test262.ModuleSourceRefusal.sound
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.ordinary
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.unicode
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.comments
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.noLine
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.misspelt
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.missingGate
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.foreign
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.duplicate
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.otherPhase
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.ordinaryPhase
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.differentHost
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.unexpected
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.asi
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.swallowed
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.unrelated
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.reordered
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.noThrow
#print axioms JsProof.Test262.ModuleSourceRefusal.Control.unknown

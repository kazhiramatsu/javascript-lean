import Test262ModuleSourceExport
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceBinding.Control

theorem direct : Pass false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩] :=
  sound (by kernel_rfl)

theorem space : Pass false
    [⟨"./m.js","import * as space from './via.js';assert.sameValue(typeof space.unit,'object');assert(space.unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩] :=
  sound (by kernel_rfl)

theorem agree : Pass true
    [⟨"./m.js","import * as space from './via.js';assert.sameValue(typeof space.unit,'object');assert(space.unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./l.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./r.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./via.js","export * from './l.js';export * from './r.js';"⟩] :=
  sound (by kernel_rfl)

theorem two : Pass true
    [⟨"./m.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./l.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./r.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./via.js","export * from './l.js';export * from './r.js';"⟩] :=
  sound (by kernel_rfl)

theorem notDouble : check true
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩] = false := by kernel_rfl

theorem notDirect : check false
    [⟨"./m.js","import * as space from './via.js';assert.sameValue(typeof space.unit,'object');assert(space.unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./l.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./r.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./via.js","export * from './l.js';export * from './r.js';"⟩] = false := by kernel_rfl

theorem incorrectSource : check true
    [⟨"./m.js","import * as space from './via.js';assert.sameValue(typeof space.unit,'object');assert(space.unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./l.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./r.js","import source unit from 'other';export{unit};"⟩,
     ⟨"./via.js","export * from './l.js';export * from './r.js';"⟩] = false := by kernel_rfl

theorem missingPath : check true
    [⟨"./m.js","import * as space from './via.js';assert.sameValue(typeof space.unit,'object');assert(space.unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./l.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./r.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./via.js","export * from './l.js';export * from './q.js';"⟩] = false := by kernel_rfl

theorem hidden : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import  unit from '<module source>';export{unit};"⟩] = false := by kernel_rfl

theorem missing : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩] = false := by kernel_rfl

theorem differentKey : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source y from '<module source>';export{y};"⟩] = false := by kernel_rfl

theorem wrongType : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'function');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩] = false := by kernel_rfl

theorem wrongInstance : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(x instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩] = false := by kernel_rfl

theorem spelled : check true
    [⟨"./m.js","import * as space from './via.js';assert.sameValue(typeof space.unit,'object');assert(space.other instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./l.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./r.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./via.js","export * from './l.js';export * from './r.js';"⟩] = false := by kernel_rfl

theorem polluted : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);throw 0;"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩] = false := by kernel_rfl

theorem alias : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{y};"⟩] = false := by kernel_rfl

theorem sameFile : check false
    [⟨"./via.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩] = false := by kernel_rfl

theorem starName : check true
    [⟨"./m.js","import * as space from './via.js';assert.sameValue(typeof space.unit,'object');assert(space.unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./l.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./r.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./via.js","export * from './l.js';export * from './l.js';"⟩] = false := by kernel_rfl

theorem extra : check false
    [⟨"./main.js","import {unit} from './via.js';assert.sameValue(typeof unit,'object');assert(unit instanceof $262.AbstractModuleSource);"⟩,
     ⟨"./via.js","import source unit from '<module source>';export{unit};"⟩,
     ⟨"./x.js",""⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleSourceBinding.Control

#print axioms JsProof.Test262.ModuleSourceBinding.distinct_namespace
#print axioms JsProof.Test262.ModuleSourceBinding.hidden
#print axioms JsProof.Test262.ModuleSourceBinding.target
#print axioms JsProof.Test262.ModuleSourceBinding.same_source
#print axioms JsProof.Test262.ModuleSourceBinding.distinct_sources
#print axioms JsProof.Test262.ModuleSourceBinding.distinct_kind
#print axioms JsProof.Test262.ModuleSourceBinding.agree
#print axioms JsProof.Test262.ModuleSourceBinding.source_read
#print axioms JsProof.Test262.ModuleSourceBinding.present
#print axioms JsProof.Test262.ModuleSourceBinding.absent
#print axioms JsProof.Test262.ModuleSourceBinding.instanceOf
#print axioms JsProof.Test262.ModuleSourceBinding.Read.parsed
#print axioms JsProof.Test262.ModuleSourceBinding.Read.decoded
#print axioms JsProof.Test262.ModuleSourceBinding.Verified.no_collision
#print axioms JsProof.Test262.ModuleSourceBinding.sound
#print axioms JsProof.Test262.ModuleSourceBinding.Control.direct
#print axioms JsProof.Test262.ModuleSourceBinding.Control.space
#print axioms JsProof.Test262.ModuleSourceBinding.Control.agree
#print axioms JsProof.Test262.ModuleSourceBinding.Control.two
#print axioms JsProof.Test262.ModuleSourceBinding.Control.notDouble
#print axioms JsProof.Test262.ModuleSourceBinding.Control.notDirect
#print axioms JsProof.Test262.ModuleSourceBinding.Control.incorrectSource
#print axioms JsProof.Test262.ModuleSourceBinding.Control.missingPath
#print axioms JsProof.Test262.ModuleSourceBinding.Control.hidden
#print axioms JsProof.Test262.ModuleSourceBinding.Control.missing
#print axioms JsProof.Test262.ModuleSourceBinding.Control.differentKey
#print axioms JsProof.Test262.ModuleSourceBinding.Control.wrongType
#print axioms JsProof.Test262.ModuleSourceBinding.Control.wrongInstance
#print axioms JsProof.Test262.ModuleSourceBinding.Control.spelled
#print axioms JsProof.Test262.ModuleSourceBinding.Control.polluted
#print axioms JsProof.Test262.ModuleSourceBinding.Control.alias
#print axioms JsProof.Test262.ModuleSourceBinding.Control.sameFile
#print axioms JsProof.Test262.ModuleSourceBinding.Control.starName
#print axioms JsProof.Test262.ModuleSourceBinding.Control.extra

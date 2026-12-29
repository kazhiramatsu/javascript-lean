import Test262ModuleMirror
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
namespace JsProof.Test262.ModuleMirror.Control
open Modules (File)

def verify (name writable : String) := "verifyProperty(ns,Symbol.toStringTag,{value:'" ++
  name ++ "',writable:" ++ writable ++ ",enumerable:false,configurable:false,});"
def label := verify "Deferred Module" "false"

def scriptPair (body : String) : List File :=
  [⟨"./r.js","import defer * as ns from './s.js';" ++ body⟩,
   ⟨"./s.js","export const zebra=26;export const apple=1;"⟩]

theorem tagged : check .tag (scriptPair label) = true := by kernel_rfl
theorem eager : check .tag (scriptPair (verify "Module" "false")) = false := by kernel_rfl
theorem writable : check .tag (scriptPair (verify "Deferred Module" "true")) = false := by kernel_rfl
theorem suffix : check .tag (scriptPair (label ++ "side();")) = false := by kernel_rfl

def suite (order expected : String) :=
  scriptPair ("assert.sameValue(typeof ns,'object');assert(!Reflect.isExtensible(ns));" ++
    "assert.sameValue(Reflect.preventExtensions(ns),true);" ++
    "assert.sameValue(Reflect.getPrototypeOf(ns),null);" ++
    "assert.sameValue(Reflect.setPrototypeOf(ns,{}),false);" ++
    "assert.sameValue(Reflect.setPrototypeOf(ns,null),true);" ++
    "assert.throws(TypeError,()=>Reflect.apply(ns,null,[]));" ++
    "assert.throws(TypeError,()=>Reflect.construct(ns,[],ns));" ++
    "assert.compareArray(Reflect.ownKeys(ns),[" ++ order ++ ",Symbol.toStringTag]);" ++
    "const desc=Reflect.getOwnPropertyDescriptor(ns,'zebra');" ++
    "assert.sameValue(desc.value," ++ expected ++ ");assert.sameValue(desc.writable,true);" ++
    "assert.sameValue(desc.enumerable,true);assert.sameValue(desc.configurable,false);" ++
    "assert.sameValue(Reflect.getOwnPropertyDescriptor(ns,'unused'),undefined);")

theorem sorted : check .exotic (suite "'apple','zebra'" "26") = true := by kernel_rfl
theorem reversed : check .exotic (suite "'zebra','apple'" "26") = false := by kernel_rfl
theorem stale : check .exotic (suite "'apple','zebra'" "1") = false := by kernel_rfl

def jsonPair (attrs src : String) : List File :=
  [⟨"./start.js","import defer * as ns from './state.json' " ++ attrs ++ ";" ++ label ++
    "assert.sameValue(typeof ns.default,'object');" ++
    "assert.sameValue(Object.getPrototypeOf(ns.default),Object.prototype);" ++
    "assert.sameValue(ns.default.note,'ok');assert.sameValue(ns.default.score,17);"⟩,
   ⟨"./state.json",src⟩]

def jsonSource := "{\"score\":17,\"note\":\"ok\"}"
def typed := "with{type:'json'}"
theorem cache : check .json (jsonPair typed jsonSource) = true := by kernel_rfl
theorem wrong : check .json (jsonPair typed "{\"note\":\"ok\",\"score\":18}") = false := by kernel_rfl
theorem absent : check .json (jsonPair "" jsonSource) = false := by kernel_rfl
theorem repeated : check .json (jsonPair "with{type:'json',type:'json'}" jsonSource) = false := by kernel_rfl
theorem bad : check .json (jsonPair typed (jsonSource ++ " null")) = false := by kernel_rfl
theorem mode : check .tag (jsonPair typed jsonSource) = false := by kernel_rfl

end JsProof.Test262.ModuleMirror.Control

#print axioms JsProof.Test262.ModuleMirror.cold
#print axioms JsProof.Test262.ModuleMirror.stable
#print axioms JsProof.Test262.ModuleMirror.cannot_invoke
#print axioms JsProof.Test262.ModuleMirror.inspected
#print axioms JsProof.Test262.ModuleMirror.Shape.sound
#print axioms JsProof.Test262.ModuleMirror.scriptRead
#print axioms JsProof.Test262.ModuleMirror.observed
#print axioms JsProof.Test262.ModuleMirror.validated
#print axioms JsProof.Test262.ModuleMirror.jsonRead
#print axioms JsProof.Test262.ModuleMirror.JSON.Reads.source
#print axioms JsProof.Test262.ModuleMirror.installed_once
#print axioms JsProof.Test262.ModuleMirror.validatedJSON
#print axioms JsProof.Test262.ModuleMirror.sound
#print axioms JsProof.Test262.ModuleMirror.Control.tagged
#print axioms JsProof.Test262.ModuleMirror.Control.eager
#print axioms JsProof.Test262.ModuleMirror.Control.writable
#print axioms JsProof.Test262.ModuleMirror.Control.suffix
#print axioms JsProof.Test262.ModuleMirror.Control.sorted
#print axioms JsProof.Test262.ModuleMirror.Control.reversed
#print axioms JsProof.Test262.ModuleMirror.Control.stale
#print axioms JsProof.Test262.ModuleMirror.Control.cache
#print axioms JsProof.Test262.ModuleMirror.Control.wrong
#print axioms JsProof.Test262.ModuleMirror.Control.absent
#print axioms JsProof.Test262.ModuleMirror.Control.repeated
#print axioms JsProof.Test262.ModuleMirror.Control.bad
#print axioms JsProof.Test262.ModuleMirror.Control.mode

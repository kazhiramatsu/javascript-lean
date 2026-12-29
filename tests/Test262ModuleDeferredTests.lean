import Test262ModuleDeferredProof
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferred.Control

private def importer (op final : String) (phase := "defer") (start := "0") :=
  "import './setup.js';import " ++ phase ++ " * as ns from './effect.js';" ++
    "assert.sameValue(globalThis.evaluations.length," ++ start ++ ");" ++ op ++
    "assert.sameValue(globalThis.evaluations.length," ++ final ++ ");"

private def setup := "globalThis.evaluations=[];"
private def effect := "globalThis.evaluations.push('ready');export let exported=8;"
private def special := "globalThis.evaluations.push('job');export function then(cb){cb();}"
private def files (script : String) (child := effect) : List Modules.File :=
  [⟨"./app.js",script⟩,⟨"./effect.js",child⟩,⟨"./setup.js",setup⟩]

private def access := "var key='then';const obj=Object.create(ns);obj[key];"
private def write := "try{ns.exported='changed';}catch(_){}"
private def viaSuper := "var key='exported';class A{constructor(){return ns;}};" ++
  "class B extends A{constructor(){super();super[key]=17;}};try{new B();}catch(_){}"
private def symbol := "var key=Symbol.toStringTag;Object.getOwnPropertyDescriptor(ns,key);"

theorem nameHidden : Pass false (files (importer access "0") special) := sound (by kernel_rfl)
theorem direct : Pass false (files (importer write "0")) := sound (by kernel_rfl)
theorem receiver : Pass false (files (importer viaSuper "1")) := sound (by kernel_rfl)
theorem tag : Pass false (files (importer symbol "0")) := sound (by kernel_rfl)
theorem names : Pass false (files (importer "Object.getOwnPropertySymbols(ns);" "1")) :=
  sound (by kernel_rfl)
theorem absent : Pass false (files (importer "var key='notExported';key in ns;" "1")) :=
  sound (by kernel_rfl)
theorem eagerRejected : check false (files (importer write "0" "")) = false := by kernel_rfl
theorem wrongEffect : check false (files (importer viaSuper "0")) = false := by kernel_rfl
theorem wrongPhase : check false (files (importer access "0" "source")) = false := by kernel_rfl
theorem paidTwice : check false (files (importer viaSuper "2")) = false := by kernel_rfl
theorem wrongFeature : check true (files (importer write "0")) = false := by kernel_rfl
theorem wrongInit : check false (files (importer write "0" "defer" "1")) = false := by kernel_rfl
theorem foreign : check false (files (importer write "0") (effect ++ "throw 0;")) = false := by kernel_rfl
theorem extra : check false (files (importer (write ++ "ns;") "0")) = false := by kernel_rfl
theorem brokenReturn : check false (files (importer
    "var key='then';class A{constructor(){return\nns;}};class B extends A{[key]=1;};try{new B();}catch(_){}"
    "0")) = false := by kernel_rfl

end JsProof.Test262.ModuleDeferred.Control

#print axioms JsProof.Test262.ModuleDeferred.first
#print axioms JsProof.Test262.ModuleDeferred.memoized
#print axioms JsProof.Test262.ModuleDeferred.then_absent
#print axioms JsProof.Test262.ModuleDeferred.tag_value
#print axioms JsProof.Test262.ModuleDeferred.immutable
#print axioms JsProof.Test262.ModuleDeferred.denied
#print axioms JsProof.Test262.ModuleDeferred.exported_list
#print axioms JsProof.Test262.ModuleDeferred.Lex.scanned
#print axioms JsProof.Test262.ModuleDeferred.Lex.Scanned.unique
#print axioms JsProof.Test262.ModuleDeferred.Read.decoded
#print axioms JsProof.Test262.ModuleDeferred.write_skips
#print axioms JsProof.Test262.ModuleDeferred.indirect_read
#print axioms JsProof.Test262.ModuleDeferred.listed_once
#print axioms JsProof.Test262.ModuleDeferred.missing_read
#print axioms JsProof.Test262.ModuleDeferred.receiver_queries
#print axioms JsProof.Test262.ModuleDeferred.private_fails
#print axioms JsProof.Test262.ModuleDeferred.descriptors
#print axioms JsProof.Test262.ModuleDeferred.membership
#print axioms JsProof.Test262.ModuleDeferred.caught_effect
#print axioms JsProof.Test262.ModuleDeferred.definitions
#print axioms JsProof.Test262.ModuleDeferred.writes
#print axioms JsProof.Test262.ModuleDeferred.operation_rule
#print axioms JsProof.Test262.ModuleDeferred.initialization
#print axioms JsProof.Test262.ModuleDeferred.Program.exact
#print axioms JsProof.Test262.ModuleDeferred.sound
#print axioms JsProof.Test262.ModuleDeferred.Verified.once
#print axioms JsProof.Test262.ModuleDeferred.Verified.unentered
#print axioms JsProof.Test262.ModuleDeferred.Control.nameHidden
#print axioms JsProof.Test262.ModuleDeferred.Control.direct
#print axioms JsProof.Test262.ModuleDeferred.Control.receiver
#print axioms JsProof.Test262.ModuleDeferred.Control.tag
#print axioms JsProof.Test262.ModuleDeferred.Control.names
#print axioms JsProof.Test262.ModuleDeferred.Control.absent
#print axioms JsProof.Test262.ModuleDeferred.Control.eagerRejected
#print axioms JsProof.Test262.ModuleDeferred.Control.wrongEffect
#print axioms JsProof.Test262.ModuleDeferred.Control.wrongPhase
#print axioms JsProof.Test262.ModuleDeferred.Control.paidTwice
#print axioms JsProof.Test262.ModuleDeferred.Control.wrongFeature
#print axioms JsProof.Test262.ModuleDeferred.Control.wrongInit
#print axioms JsProof.Test262.ModuleDeferred.Control.foreign
#print axioms JsProof.Test262.ModuleDeferred.Control.extra
#print axioms JsProof.Test262.ModuleDeferred.Control.brokenReturn

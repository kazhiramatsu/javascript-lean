import Test262DynamicSourceObjectProof
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSourceObject.Control

theorem direct : ∀ strict, Pass strict
    [⟨"./a.js","import.source('<module source>');"⟩] :=
  both (by kernel_rfl)

theorem duplicated : ∀ strict, Pass strict
    [⟨"./a.js","var smoosh;function smoosh(){} if(true){import.source('<module source>');}"⟩] :=
  both (by kernel_rfl)

theorem loopOnce : ∀ strict, Pass strict
    [⟨"./a.js","let x=0;while(!x){x++;import.source('<module source>');}"⟩] :=
  both (by kernel_rfl)

theorem usingWith : Pass false
    [⟨"./a.js","with (import.source('<module source>')){assert.sameValue(then,Promise.prototype.then);assert.sameValue(constructor,Promise);}"⟩] :=
  sound (by kernel_rfl)

theorem wrongScope : check false
    [⟨"./a.js","with (import.source('<module source>')){assert.sameValue(then,Promise);assert.sameValue(constructor,Promise);} "⟩] = false := by kernel_rfl

theorem strictWith : check true
    [⟨"./a.js","with({}){import.source('<module source>');}"⟩] = false := by kernel_rfl

theorem missing : check true
    [⟨"./a.js","import.source('orm');"⟩] = false := by kernel_rfl

theorem empty : check true
    [⟨"./a.js","import.source('');"⟩] = false := by kernel_rfl

theorem ordinary : check true
    [⟨"./a.js","import('<module source>');"⟩] = false := by kernel_rfl

theorem deferPhase : check true
    [⟨"./a.js","import.defer('<module source>');"⟩] = false := by kernel_rfl

theorem dead : check true
    [⟨"./a.js","if(false){import.source('<module source>');}"⟩] = false := by kernel_rfl

theorem forever : check true
    [⟨"./a.js","do{import.source('<module source>');}while(true);"⟩] = false := by kernel_rfl

theorem twice : check true
    [⟨"./a.js","import.source('<module source>');import.source('<module source>');"⟩] = false := by kernel_rfl

theorem differentName : check true
    [⟨"./a.js","var first;function smoosh(){}import.source('<module source>');"⟩] = false := by kernel_rfl

theorem unusedFile : check true
    [⟨"./a.js","import.source('<module source>');"⟩,⟨"./b.js",""⟩] = false := by kernel_rfl

end JsProof.Test262.DynamicSourceObject.Control

#print axioms JsProof.Test262.DynamicSourceObject.decoded
#print axioms JsProof.Test262.DynamicSourceObject.step
#print axioms JsProof.Test262.DynamicSourceObject.delivers
#print axioms JsProof.Test262.DynamicSourceObject.accepted
#print axioms JsProof.Test262.DynamicSourceObject.sound
#print axioms JsProof.Test262.DynamicSourceObject.both
#print axioms JsProof.Test262.DynamicSourceObject.Control.direct
#print axioms JsProof.Test262.DynamicSourceObject.Control.duplicated
#print axioms JsProof.Test262.DynamicSourceObject.Control.loopOnce
#print axioms JsProof.Test262.DynamicSourceObject.Control.usingWith
#print axioms JsProof.Test262.DynamicSourceObject.Control.wrongScope
#print axioms JsProof.Test262.DynamicSourceObject.Control.strictWith
#print axioms JsProof.Test262.DynamicSourceObject.Control.missing
#print axioms JsProof.Test262.DynamicSourceObject.Control.empty
#print axioms JsProof.Test262.DynamicSourceObject.Control.ordinary
#print axioms JsProof.Test262.DynamicSourceObject.Control.deferPhase
#print axioms JsProof.Test262.DynamicSourceObject.Control.dead
#print axioms JsProof.Test262.DynamicSourceObject.Control.forever
#print axioms JsProof.Test262.DynamicSourceObject.Control.twice
#print axioms JsProof.Test262.DynamicSourceObject.Control.differentName
#print axioms JsProof.Test262.DynamicSourceObject.Control.unusedFile

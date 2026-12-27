import Test262SpeciesPropertyOutcome
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesProperties.Controls

private def checked (source : String) : Option Verdict :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => verdict ss
    | none => none
  | .error _ => none

theorem flatMap_returned_accepted : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:6});"# = some .accepted := by kernel_rfl

theorem flatMap_returned_stale : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:3});"# = some .helperRejected := by kernel_rfl

theorem flatMap_returned_readonly : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:false,enumerable:true,configurable:true,value:6});"# = some .helperRejected := by kernel_rfl

theorem flatMap_returned_hidden : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:true,enumerable:false,configurable:true,value:6});"# = some .helperRejected := by kernel_rfl

theorem flatMap_returned_permanent : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:true,enumerable:true,configurable:false,value:6});"# = some .helperRejected := by kernel_rfl

theorem flatMap_returned_blocked : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:false,value:3,configurable:false,writable:false,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:6});"# = some .typeError := by kernel_rfl

theorem flatMap_returned_nonconfig_writable : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:true,value:3,configurable:false,writable:true,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:6});"# = some .typeError := by kernel_rfl

theorem flatMap_returned_prewritable : checked r#"var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,"0",{enumerable:true,value:3,configurable:true,writable:true,});return buffer;};var out=list.flatMap(function(saved){return saved;});verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:6});"# = some .accepted := by kernel_rfl

theorem flatMap_receiver_accepted : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:true,writable:false,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:true,enumerable:true,configurable:true,value:6});"# = some .accepted := by kernel_rfl

theorem flatMap_receiver_stale : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:true,writable:false,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:true,enumerable:true,configurable:true,value:3});"# = some .helperRejected := by kernel_rfl

theorem flatMap_receiver_readonly : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:true,writable:false,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:false,enumerable:true,configurable:true,value:6});"# = some .helperRejected := by kernel_rfl

theorem flatMap_receiver_hidden : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:true,writable:false,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:true,enumerable:false,configurable:true,value:6});"# = some .helperRejected := by kernel_rfl

theorem flatMap_receiver_permanent : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:true,writable:false,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:true,enumerable:true,configurable:false,value:6});"# = some .helperRejected := by kernel_rfl

theorem flatMap_receiver_blocked : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:false,writable:false,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:true,enumerable:true,configurable:true,value:6});"# = some .typeError := by kernel_rfl

theorem flatMap_receiver_nonconfig_writable : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:true,value:3,configurable:false,writable:true,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:true,enumerable:true,configurable:true,value:6});"# = some .typeError := by kernel_rfl

theorem flatMap_receiver_prewritable : checked r#"var Produce=function(size){Object.defineProperty(this,0,{enumerable:true,value:3,configurable:true,writable:true,});};var list=[[6,7]];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.flatMap(function(saved){return saved;});verifyProperty(out,"0",{writable:true,enumerable:true,configurable:true,value:6});"# = some .accepted := by kernel_rfl

end JsProof.Test262.SpeciesProperties.Controls

#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_accepted
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_stale
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_readonly
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_hidden
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_permanent
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_blocked
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_nonconfig_writable
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_returned_prewritable
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_accepted
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_stale
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_readonly
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_hidden
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_permanent
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_blocked
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_nonconfig_writable
#print axioms JsProof.Test262.SpeciesProperties.Controls.flatMap_receiver_prewritable

import Test262AnnexMethods
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
namespace JsProof.Test262.AnnexMethods.Examples
open Values

def inspect (s : String) : Option Bool := do
  let .ok ts := Source.lexAll s | none
  let xs ← Properties.parse ts
  return Properties.check (properties xs) xs

def field (target key expected : String) :=
  inspect ("verifyProperty(" ++ target ++ ",'" ++ key ++
    "',{writable:false,enumerable:false,configurable:true,value:" ++ expected ++ ",});")

example : field "String.prototype.trimRight" "name" "'trimEnd'" = some true := by kernel_rfl
example : field "String.prototype.trimRight" "name" "'trimRight'" = some false := by kernel_rfl
example : field "Date.prototype.toGMTString" "name" "'toUTCString'" = some true := by kernel_rfl
example : field "Date.prototype.getYear" "length" "1" = some false := by kernel_rfl
example : field "Date.prototype.setYear" "length" "1" = some true := by kernel_rfl
example : field "String.prototype.link" "length" "1" = some true := by kernel_rfl
example : field "String.prototype.substr" "length" "2" = some true := by kernel_rfl
example : field "String.prototype.small" "length" "1" = some false := by kernel_rfl
example : field "String.prototype.small" "name" "'small'" = some true := by kernel_rfl
example : field "String.prototype.big" "name" "'small'" = some false := by kernel_rfl
example : field "escape" "length" "1" = some true := by kernel_rfl
example : field "unescape" "name" "'unescape'" = some true := by kernel_rfl
example : field "decodeURI" "length" "1" = some false := by kernel_rfl
example : field "Object.prototype.anchor" "name" "'anchor'" = some false := by kernel_rfl
example : inspect "verifyProperty(String.prototype,'fontcolor',{writable:true,enumerable:false,configurable:true});" =
    some true := by kernel_rfl
example : inspect "verifyProperty(String.prototype,'sup',{writable:false,enumerable:false,configurable:true});" =
    some false := by kernel_rfl

def attempt (target body : String) : Option Bool := do
  let text := "assert.sameValue(isConstructor(" ++ target ++
    "),false,'not constructible'); assert.throws(TypeError,()=>{" ++ body ++ "});"
  let .ok ts := Arrow.lexAll text | none
  let xs ← Constructors.parse ts
  return Constructors.check library xs

example : attempt "String.prototype.strike" "new String.prototype.strike();" =
    some true := by kernel_rfl
example : attempt "Date.prototype.setYear" "let date = new Date(Date.now()); new date.setYear();" =
    some true := by kernel_rfl
example : attempt "Date.prototype.getYear" "let date = new Date(Date.now()); new date.toUTCString();" =
    some false := by kernel_rfl
example : attempt "String.prototype.link" "new String.prototype.constructor();" =
    some false := by kernel_rfl
example : attempt "String.prototype.link" "new Date.prototype.setYear();" =
    some false := by kernel_rfl

end JsProof.Test262.AnnexMethods.Examples

#print axioms JsProof.Test262.AnnexMethods.path_only
#print axioms JsProof.Test262.AnnexMethods.probe
#print axioms JsProof.Test262.AnnexMethods.no_construct

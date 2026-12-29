import Test262ModuleShadow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.ModuleShadow.Control

def client (key arms : String) :=
  "assert.sameValue(typeof ShadowRealm.prototype.importValue,'function');" ++
  "const r=new ShadowRealm();r.importValue('./leaf.js','" ++ key ++ "').then(" ++
  arms ++ ").then($DONE,$DONE);"

def ok := "x=>{assert.sameValue(x,23);}"
def reject := "()=>{throw new Test262Error('unexpected');},err=>{" ++
  "assert.sameValue(Object.getPrototypeOf(err),TypeError.prototype);}"

def root (key arms : String) : Modules.File := ⟨"./root.mjs",client key arms⟩
def exampleFiles (key arms src : String) : List Modules.File :=
  [root key arms,⟨"./leaf.js",src⟩]

def code := "export var n=23;"

theorem value : Pass (exampleFiles "n" ok code) := sound (by kernel_rfl)
theorem missing : Pass (exampleFiles "absent" reject code) := sound (by kernel_rfl)
theorem thrown : Pass (exampleFiles "key" reject "throw new Error('leaf');") :=
  sound (by kernel_rfl)
theorem syntax_invalid : Pass (exampleFiles "key" reject "Top next;") := sound (by kernel_rfl)
theorem split_line : check (exampleFiles "key" reject "Top\nnext;") = false := by kernel_rfl
theorem binary : check (exampleFiles "key" reject "Top in other;") = false := by kernel_rfl
theorem wrong_branch : check (exampleFiles "n" reject code) = false := by kernel_rfl
theorem wrong_value : check (exampleFiles "n" ok "export var n=22;") = false := by kernel_rfl
theorem no_file : check [root "n" reject] = false := by kernel_rfl
theorem wrong_file : check [root "n" reject,⟨"./other.js",code⟩] = false := by kernel_rfl
theorem then_guard : check (exampleFiles "then" ok "export var then=23;") = false := by kernel_rfl
theorem extra : check (exampleFiles "n" ok (code ++ "throw new Error('later');")) = false :=
  by kernel_rfl

end JsProof.Test262.ModuleShadow.Control

#print axioms JsProof.Test262.ModuleShadow.Read.syntax_error
#print axioms JsProof.Test262.ModuleShadow.projected
#print axioms JsProof.Test262.ModuleShadow.loaded
#print axioms JsProof.Test262.ModuleShadow.error_at
#print axioms JsProof.Test262.ModuleShadow.caller_error
#print axioms JsProof.Test262.ModuleShadow.transfer
#print axioms JsProof.Test262.ModuleShadow.delivered
#print axioms JsProof.Test262.ModuleShadow.bad_source
#print axioms JsProof.Test262.ModuleShadow.evaluated
#print axioms JsProof.Test262.ModuleShadow.sound
#print axioms JsProof.Test262.ModuleShadow.Control.value
#print axioms JsProof.Test262.ModuleShadow.Control.missing
#print axioms JsProof.Test262.ModuleShadow.Control.thrown
#print axioms JsProof.Test262.ModuleShadow.Control.syntax_invalid
#print axioms JsProof.Test262.ModuleShadow.Control.split_line
#print axioms JsProof.Test262.ModuleShadow.Control.binary
#print axioms JsProof.Test262.ModuleShadow.Control.wrong_branch
#print axioms JsProof.Test262.ModuleShadow.Control.wrong_value
#print axioms JsProof.Test262.ModuleShadow.Control.no_file
#print axioms JsProof.Test262.ModuleShadow.Control.wrong_file
#print axioms JsProof.Test262.ModuleShadow.Control.then_guard
#print axioms JsProof.Test262.ModuleShadow.Control.extra

import Test262ModuleAwaitKeys
import Test262Reflexivity

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAwaitKeys.Boundary

theorem bareDefinition : probe [⟨"./root.js",r#"try { let o = { [8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem bareReference : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem innerAwait : probe [⟨"./root.js",r#"try { let o = { [await await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem afterComma : probe [⟨"./root.js",r#"try { let o = { [await 8,1]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem suffix : probe [⟨"./root.js",r#"try { let o = { [await 8 + 1]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem argument : probe [⟨"./root.js",r#"try { let o = { [f(await 8)]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem swapped : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[String(await 8 + 1)], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem initializer : probe [⟨"./root.js",r#"try { let o = { [await 8]: await 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem rhs : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], await 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem noBinding : probe [⟨"./root.js",r#"try { let String = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem writeBefore : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; o[await 8] = 4; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem noAssertion : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 };  } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem missingCatch : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); }  $DONE();"#⟩] = none := by kernel_rfl
theorem wrongCatch : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (x) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem hiddenDone : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch ($DONE) { $DONE($DONE); } $DONE();"#⟩] = none := by kernel_rfl
theorem missingFinal : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); }"#⟩] = none := by kernel_rfl
theorem badFinal : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE(0);"#⟩] = none := by kernel_rfl
theorem tooLarge : probe [⟨"./root.js",r#"try { let o = { [await 2147483648]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem priorMismatch : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 42); assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem trailing : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE(); throw 1;"#⟩] = none := by kernel_rfl
theorem extraInput : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩, ⟨"./f.js",""⟩] = none := by kernel_rfl
theorem empty : probe [] = none := by kernel_rfl
theorem jsonEntry : probe [⟨"./root.json",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = none := by kernel_rfl
theorem missingHeader : probeParts [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] "/*---*/" r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"# = none := by kernel_rfl
theorem activeHeader : probeParts [⟨"./root.js",r#"throw 1;try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] "throw 1;" r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"# = none := by kernel_rfl
theorem mjsEntry : probe [⟨"./root.mjs",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl

#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.bareDefinition
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.bareReference
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.innerAwait
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.afterComma
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.suffix
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.argument
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.swapped
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.initializer
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.rhs
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.noBinding
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.writeBefore
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.noAssertion
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.missingCatch
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.wrongCatch
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.hiddenDone
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.missingFinal
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.badFinal
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.tooLarge
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.priorMismatch
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.trailing
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.extraInput
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.empty
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.jsonEntry
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.missingHeader
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.activeHeader
#print axioms JsProof.Test262.ModuleAwaitKeys.Boundary.mjsEntry

end JsProof.Test262.ModuleAwaitKeys.Boundary

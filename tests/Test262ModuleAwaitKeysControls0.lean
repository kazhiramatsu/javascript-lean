import Test262ModuleAwaitKeys
import Test262Reflexivity

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAwaitKeys.Controls0

theorem keyLiteral : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 21); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyLiteralWrong : probe [⟨"./root.js",r#"try { let o = { [await 8]: 21 }; assert.sameValue(o[await 8], 22); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyExplicit : probe [⟨"./root.js",r#"try { let o = { [await 42]: 8 }; assert.sameValue(o[String(await 42)], 8); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyExplicitWrong : probe [⟨"./root.js",r#"try { let o = { [await 42]: 8 }; assert.sameValue(o[String(await 42)], 9); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyMethod : probe [⟨"./root.js",r#"try { class A { [await 5]() { return 6; } } let a = new A(); assert.sameValue(a[await 5](), 6); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyMethodWrong : probe [⟨"./root.js",r#"try { class A { [await 5]() { return 6; } } let a = new A(); assert.sameValue(a[await 5](), 7); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyStatic : probe [⟨"./root.js",r#"try { let B = class { static [await 1]() { return 7; } }; assert.sameValue(B[String(await 1)](), 7); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyStaticWrong : probe [⟨"./root.js",r#"try { let B = class { static [await 1]() { return 7; } }; assert.sameValue(B[String(await 1)](), 8); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyGetter : probe [⟨"./root.js",r#"try { let C = class { get [await 12]() { return 3; } }; let c = new C(); assert.sameValue(c[await 12], 3); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyGetterWrong : probe [⟨"./root.js",r#"try { let C = class { get [await 12]() { return 3; } }; let c = new C(); assert.sameValue(c[await 12], 4); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keySetter : probe [⟨"./root.js",r#"try { class C { static set [await 2](v) { return 81; } } assert.sameValue(C[String(await 2)] = 5, 5); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keySetterWrong : probe [⟨"./root.js",r#"try { class C { static set [await 2](v) { return 81; } } assert.sameValue(C[String(await 2)] = 5, 6); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyField : probe [⟨"./root.js",r#"try { class C { [await 7] = 15; static [await 7] = 3; } let c = new C(); assert.sameValue(C[await 7],3); assert.sameValue(c[String(await 7)], 15); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyFieldWrong : probe [⟨"./root.js",r#"try { class C { [await 7] = 15; static [await 7] = 3; } let c = new C(); assert.sameValue(C[await 7],3); assert.sameValue(c[String(await 7)], 16); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyArrow : probe [⟨"./root.js",r#"try { class C { static [await 2] = () => { return 3; }; } assert.sameValue(C[await 2](), 3); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyArrowWrong : probe [⟨"./root.js",r#"try { class C { static [await 2] = () => { return 3; }; } assert.sameValue(C[await 2](), 4); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyOverwrite : probe [⟨"./root.js",r#"try { let o = { [await 1]: 4, [await 2]: 9, [await 1]: 8 }; assert.sameValue(o[await 2],9); assert.sameValue(o[await 1], 8); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyOverwriteWrong : probe [⟨"./root.js",r#"try { let o = { [await 1]: 4, [await 2]: 9, [await 1]: 8 }; assert.sameValue(o[await 2],9); assert.sameValue(o[await 1], 9); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl
theorem keyMutation : probe [⟨"./root.js",r#"try { let o = { [await 0]: 42 }; assert.sameValue(o[await 0] = 2,2); assert.sameValue(o[String(await 0)], 2); } catch (e) { $DONE(e); } $DONE();"#⟩] = some true := by kernel_rfl
theorem keyMutationWrong : probe [⟨"./root.js",r#"try { let o = { [await 0]: 42 }; assert.sameValue(o[await 0] = 2,2); assert.sameValue(o[String(await 0)], 3); } catch (e) { $DONE(e); } $DONE();"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyLiteral
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyLiteralWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyExplicit
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyExplicitWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyMethod
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyMethodWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyStatic
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyStaticWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyGetter
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyGetterWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keySetter
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keySetterWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyField
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyFieldWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyArrow
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyArrowWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyOverwrite
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyOverwriteWrong
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyMutation
#print axioms JsProof.Test262.ModuleAwaitKeys.Controls0.keyMutationWrong

end JsProof.Test262.ModuleAwaitKeys.Controls0

import Test262ModuleMetaPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleMeta.Controls

theorem evalDirectNamed : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('import {x as y} from "./a.js";');});"#⟩] = some true := by kernel_rfl

theorem evalDirectNamedWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){eval('import {x as y} from "./a.js";');});"#⟩] = some false := by kernel_rfl

theorem evalIndirectNamed : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){(0,eval)('import {x as y} from "./a.js";');});"#⟩] = some true := by kernel_rfl

theorem evalIndirectNamedWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){(0,eval)('import {x as y} from "./a.js";');});"#⟩] = some false := by kernel_rfl

theorem evalDirectSideEffect : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('import "./b.js";');});"#⟩] = some true := by kernel_rfl

theorem evalDirectSideEffectWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){eval('import "./b.js";');});"#⟩] = some false := by kernel_rfl

theorem evalIndirectSideEffect : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){(0,eval)('import "./b.js";');});"#⟩] = some true := by kernel_rfl

theorem evalIndirectSideEffectWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){(0,eval)('import "./b.js";');});"#⟩] = some false := by kernel_rfl

theorem evalDirectDefault : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('export default 3;');});"#⟩] = some true := by kernel_rfl

theorem evalDirectDefaultWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){eval('export default 3;');});"#⟩] = some false := by kernel_rfl

theorem evalIndirectDefault : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){(0,eval)('export default 3;');});"#⟩] = some true := by kernel_rfl

theorem evalIndirectDefaultWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){(0,eval)('export default 3;');});"#⟩] = some false := by kernel_rfl

theorem evalDirectEmpty : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('export {};');});"#⟩] = some true := by kernel_rfl

theorem evalDirectEmptyWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){eval('export {};');});"#⟩] = some false := by kernel_rfl

theorem evalIndirectEmpty : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){(0,eval)('export {};');});"#⟩] = some true := by kernel_rfl

theorem evalIndirectEmptyWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){(0,eval)('export {};');});"#⟩] = some false := by kernel_rfl

theorem evalDirectStar : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('export * from "./a.js";');});"#⟩] = some true := by kernel_rfl

theorem evalDirectStarWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){eval('export * from "./a.js";');});"#⟩] = some false := by kernel_rfl

theorem evalIndirectStar : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){(0,eval)('export * from "./a.js";');});"#⟩] = some true := by kernel_rfl

theorem evalIndirectStarWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){(0,eval)('export * from "./a.js";');});"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleMeta.Controls

#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectNamed
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectNamedWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectNamed
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectNamedWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectSideEffect
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectSideEffectWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectSideEffect
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectSideEffectWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectDefault
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectDefaultWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectDefault
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectDefaultWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectEmpty
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectEmptyWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectEmpty
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectEmptyWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectStar
#print axioms JsProof.Test262.ModuleMeta.Controls.evalDirectStarWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectStar
#print axioms JsProof.Test262.ModuleMeta.Controls.evalIndirectStarWrong

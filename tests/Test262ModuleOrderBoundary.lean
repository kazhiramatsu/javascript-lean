import Test262ModuleOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder.Controls

-- Rename every binding, reverse the signal list and reorder the files.
-- Both models must still compute the trace from their respective rules.
def sample : List Modules.File :=
  [⟨"./root.js",r#"import {go as x,parent as t,leaf as s} from './lib.js';let seq=[];const joined=Promise.all([s.promise.then(()=>import('./late.js').finally(()=>seq.push('parent'))).catch(()=>{}),import('./early.js').finally(()=>seq.push('leaf')).catch(()=>{})]);Promise.all([s.promise,t.promise]).then(x.reject);joined.then(()=>{assert.compareArray(seq,['leaf','parent']);$DONE();});"#⟩,
   ⟨"./late.js",r#"import './second.js';import './early.js';"#⟩,
   ⟨"./early.js",r#"import './first.js';import {go as wait} from './lib.js';await wait.promise;"#⟩,
   ⟨"./first.js",r#"import {leaf} from './lib.js';leaf.resolve();"#⟩,
   ⟨"./second.js",r#"import {parent as a} from './lib.js';a.resolve();"#⟩,
   ⟨"./lib.js",r#"export const parent=Promise.withResolvers();export const leaf=Promise.withResolvers();export const go=Promise.withResolvers();"#⟩]

theorem editions : Evidence true sample := sound (by kernel_rfl)

theorem success : Evidence false
    [⟨"./root.js",r#"import {go as x,parent as t,leaf as s} from './lib.js';let seq=[];const joined=Promise.all([s.promise.then(()=>import('./late.js').finally(()=>seq.push('parent'))).catch(()=>{}),import('./early.js').finally(()=>seq.push('leaf')).catch(()=>{})]);Promise.all([s.promise,t.promise]).then(x.resolve);joined.then(()=>{assert.compareArray(seq,['leaf','parent']);$DONE();});"#⟩,
     ⟨"./late.js",r#"import './second.js';import './early.js';"#⟩,
     ⟨"./early.js",r#"import './first.js';import {go as wait} from './lib.js';await wait.promise;"#⟩,
     ⟨"./first.js",r#"import {leaf} from './lib.js';leaf.resolve();"#⟩,
     ⟨"./second.js",r#"import {parent as a} from './lib.js';a.resolve();"#⟩,
     ⟨"./lib.js",r#"export const parent=Promise.withResolvers();export const leaf=Promise.withResolvers();export const go=Promise.withResolvers();"#⟩] :=
  sound (by kernel_rfl)

-- A real graph ceases to meet the preconditions if a different handle
-- unblocks the leaf, the parent visits a different dependency, or the
-- caller waits on only one start signal.
-- Use complete replacement sources so the negative cases reduce in the kernel.
def change (key text : String) :=
  sample.map fun f => if f.name = key then {f with source := text} else f

theorem swappedBlocker : (decode (change "./early.js"
    "import './first.js';import {parent as wait} from './lib.js';await wait.promise;")).isNone = true := by kernel_rfl

theorem unrelated : (decode (change "./late.js"
    "import './second.js';import './lib.js';")).isNone = true := by kernel_rfl

theorem missingStart : (decode (change "./root.js"
    "import {go as x,parent as t,leaf as s} from './lib.js';let seq=[];const joined=Promise.all([s.promise.then(()=>import('./late.js').finally(()=>seq.push('parent'))).catch(()=>{}),import('./early.js').finally(()=>seq.push('leaf')).catch(()=>{})]);Promise.all([s.promise,s.promise]).then(x.reject);joined.then(()=>{assert.compareArray(seq,['leaf','parent']);$DONE();});")).isNone = true := by kernel_rfl

theorem duplicate : (decode (change "./lib.js"
    "export const parent=Promise.withResolvers();export const leaf=Promise.withResolvers();export const leaf=Promise.withResolvers();")).isNone = true := by kernel_rfl

theorem wrongTrigger : (decode (change "./root.js"
    "import {go as x,parent as t,leaf as s} from './lib.js';let seq=[];const joined=Promise.all([t.promise.then(()=>import('./late.js').finally(()=>seq.push('parent'))).catch(()=>{}),import('./early.js').finally(()=>seq.push('leaf')).catch(()=>{})]);Promise.all([s.promise,t.promise]).then(x.reject);joined.then(()=>{assert.compareArray(seq,['leaf','parent']);$DONE();});")).isNone = true := by kernel_rfl

theorem sameSignal : (decode (change "./second.js"
    "import {leaf as a} from './lib.js';a.resolve();")).isNone = true := by kernel_rfl

theorem duplicateFile : (decode (sample ++ sample)).isNone = true := by kernel_rfl

theorem missingFile : (decode (sample.dropLast)).isNone = true := by kernel_rfl

theorem trailing : (decode (change "./root.js"
    "import {go as x,parent as t,leaf as s} from './lib.js';let seq=[];const joined=Promise.all([s.promise.then(()=>import('./late.js').finally(()=>seq.push('parent'))).catch(()=>{}),import('./early.js').finally(()=>seq.push('leaf')).catch(()=>{})]);Promise.all([s.promise,t.promise]).then(x.reject);joined.then(()=>{assert.compareArray(seq,['leaf','parent']);$DONE();$DONE();});")).isNone = true := by kernel_rfl

theorem arrowBreak : (decode (change "./root.js"
    "import {go as x,parent as t,leaf as s} from './lib.js';let seq=[];const joined=Promise.all([s.promise.then(()\n=>import('./late.js').finally(()\n=>seq.push('parent'))).catch(()\n=>{}),import('./early.js').finally(()\n=>seq.push('leaf')).catch(()\n=>{})]);Promise.all([s.promise,t.promise]).then(x.reject);joined.then(()\n=>{assert.compareArray(seq,['leaf','parent']);$DONE();});")).isNone = true := by kernel_rfl

theorem disjoint : (decode (change "./lib.js"
    "export const parent=Other.withResolvers();export const leaf=Other.withResolvers();export const go=Other.withResolvers();")).isNone = true := by kernel_rfl

theorem labels : check true (change "./root.js"
    "import {go as x,parent as t,leaf as s} from './lib.js';let seq=[];const joined=Promise.all([s.promise.then(()=>import('./late.js').finally(()=>seq.push('parent'))).catch(()=>{}),import('./early.js').finally(()=>seq.push('leaf')).catch(()=>{})]);Promise.all([s.promise,t.promise]).then(x.reject);joined.then(()=>{assert.compareArray(seq,['parent','leaf']);$DONE();});") = false :=
  by kernel_rfl

end JsProof.Test262.ModuleOrder.Controls

#print axioms JsProof.Test262.ModuleOrder.Controls.editions
#print axioms JsProof.Test262.ModuleOrder.Controls.success
#print axioms JsProof.Test262.ModuleOrder.Controls.swappedBlocker
#print axioms JsProof.Test262.ModuleOrder.Controls.unrelated
#print axioms JsProof.Test262.ModuleOrder.Controls.missingStart
#print axioms JsProof.Test262.ModuleOrder.Controls.duplicate
#print axioms JsProof.Test262.ModuleOrder.Controls.wrongTrigger
#print axioms JsProof.Test262.ModuleOrder.Controls.sameSignal
#print axioms JsProof.Test262.ModuleOrder.Controls.duplicateFile
#print axioms JsProof.Test262.ModuleOrder.Controls.missingFile
#print axioms JsProof.Test262.ModuleOrder.Controls.trailing
#print axioms JsProof.Test262.ModuleOrder.Controls.arrowBreak
#print axioms JsProof.Test262.ModuleOrder.Controls.disjoint
#print axioms JsProof.Test262.ModuleOrder.Controls.labels

import Test262DynamicSource
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSource.Control

theorem literal : ∀ strict, Pass strict
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] :=
  both (by kernel_rfl)

theorem method : ∀ strict, Pass strict
    [⟨"./root.js","const tag={toString(){return './b.js';}};import.source(tag).catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] :=
  both (by kernel_rfl)

theorem abrupt : ∀ strict, Pass strict
    [⟨"./root.js","const tag={toString(){throw 'stopped';}};import.source(tag).catch(err=>{assert.sameValue(err,'stopped');}).then($DONE,$DONE);"⟩] :=
  both (by kernel_rfl)

theorem generator : ∀ strict, Pass strict
    [⟨"./root.js","async function* g(){return await import.source('./b.js');}g().next().catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] :=
  both (by kernel_rfl)

theorem wrongName : check false
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'TypeError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem wrongValue : check false
    [⟨"./root.js","const tag={toString(){throw 'stopped';}};import.source(tag).catch(err=>{assert.sameValue(err,'moved');}).then($DONE,$DONE);"⟩] = false := by kernel_rfl

theorem unexpectedDependency : check false
    [⟨"./root.js","const tag={toString(){throw 'stopped';}};import.source(tag).catch(err=>{assert.sameValue(err,'stopped');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem missing : check false
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩] = false := by kernel_rfl

theorem unused : check false
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩, ⟨"./c.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem different : check false
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./c.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem ordinary : check false
    [⟨"./root.js","import('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem mismatched : check false
    [⟨"./root.js","const tag={toString(){return './b.js';}};import.source(other).catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem masked : check false
    [⟨"./root.js","const tag={toString(){return './b.js';}};function tag(){import.source(tag).catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);}tag();"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem options : check false
    [⟨"./root.js","import.source('./b.js',{}).catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem spread : check false
    [⟨"./root.js","import.source(...tag).catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem returnBreak : check false
    [⟨"./root.js","const tag={toString(){return\n'./b.js';}};import.source(tag).catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem noExecution : check false
    [⟨"./root.js","if (false){import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);}"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem nonempty : check false
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","throw new Error();"⟩] = false := by kernel_rfl

theorem comments : check false
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.js","/* unclosed"⟩] = false := by kernel_rfl

theorem trailing : check false
    [⟨"./root.js","import.source('./b.js').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);$DONE();"⟩, ⟨"./b.js","// reserved\\n"⟩] = false := by kernel_rfl

theorem json : check false
    [⟨"./root.js","import.source('./b.json').catch(err=>{assert.sameValue(err.name,'SyntaxError');}).then($DONE,$DONE);"⟩, ⟨"./b.json","// reserved\\n"⟩] = false := by kernel_rfl

end JsProof.Test262.DynamicSource.Control

#print axioms JsProof.Test262.DynamicSource.decoded
#print axioms JsProof.Test262.DynamicSource.missing_source
#print axioms JsProof.Test262.DynamicSource.supplied_source
#print axioms JsProof.Test262.DynamicSource.converted
#print axioms JsProof.Test262.DynamicSource.loaded
#print axioms JsProof.Test262.DynamicSource.rejected
#print axioms JsProof.Test262.DynamicSource.abrupt_no_request
#print axioms JsProof.Test262.DynamicSource.javascript_request
#print axioms JsProof.Test262.DynamicSource.sound
#print axioms JsProof.Test262.DynamicSource.both
#print axioms JsProof.Test262.DynamicSource.Proven.complete
#print axioms JsProof.Test262.DynamicSource.Proven.timings
#print axioms JsProof.Test262.DynamicSource.Control.literal
#print axioms JsProof.Test262.DynamicSource.Control.method
#print axioms JsProof.Test262.DynamicSource.Control.abrupt
#print axioms JsProof.Test262.DynamicSource.Control.generator
#print axioms JsProof.Test262.DynamicSource.Control.wrongName
#print axioms JsProof.Test262.DynamicSource.Control.wrongValue
#print axioms JsProof.Test262.DynamicSource.Control.unexpectedDependency
#print axioms JsProof.Test262.DynamicSource.Control.missing
#print axioms JsProof.Test262.DynamicSource.Control.unused
#print axioms JsProof.Test262.DynamicSource.Control.different
#print axioms JsProof.Test262.DynamicSource.Control.ordinary
#print axioms JsProof.Test262.DynamicSource.Control.mismatched
#print axioms JsProof.Test262.DynamicSource.Control.masked
#print axioms JsProof.Test262.DynamicSource.Control.options
#print axioms JsProof.Test262.DynamicSource.Control.spread
#print axioms JsProof.Test262.DynamicSource.Control.returnBreak
#print axioms JsProof.Test262.DynamicSource.Control.noExecution
#print axioms JsProof.Test262.DynamicSource.Control.nonempty
#print axioms JsProof.Test262.DynamicSource.Control.comments
#print axioms JsProof.Test262.DynamicSource.Control.trailing
#print axioms JsProof.Test262.DynamicSource.Control.json

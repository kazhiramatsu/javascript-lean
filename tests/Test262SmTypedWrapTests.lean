import Test262SmTypedWrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedWrap.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open GeneratorMeta (ascii)

def valid : Program :=
  ⟨⟨ascii "new ",ascii "([3,1]);"⟩,[3,1],ascii "x",ascii "var origSpecies=Object.getOwnPropertyDescriptor(ArrayBuffer,Symbol.species);var modSpecies={get(){throw new Error(\"x\");}};",ascii "Object.defineProperty(ArrayBuffer,Symbol.species,modSpecies);",ascii "Object.defineProperty(ArrayBuffer,Symbol.species,origSpecies);"⟩
example : approved valid = true := by kernel_rfl
example : inRealm {valid with items := [1,3]} .int8 = false := by kernel_rfl
example : reads valid.restore (fun t => decide (define false t = some [])) = false := by kernel_rfl
example : reads (valid.vars ++ ascii "run();") (fun t => decide (setup "var" t = some (valid.message,[]))) = false := by kernel_rfl
example : reads valid.vars (fun t => decide (setup "let" t = some (valid.message,[]))) = false := by kernel_rfl
example : reads (valid.restore ++ ascii "run();") (fun t => decide (define true t = some [])) = false := by kernel_rfl
example : ((lex "g.eval(`new ${ctor2.name}([3,1]);`);").toOption.bind (expand "ctor")) = none := by kernel_rfl

example : ((lex "let g=$262.createRealm().global;\nfor(let ctor of typedArrayConstructors){let a=g.eval(`new ${ctor.name}([3,1]);`);for(let ctor2 of typedArrayConstructors){let b=new ctor2(a);assert.sameValue(Object.getPrototypeOf(b).constructor,ctor2);assert.sameValue(Object.getPrototypeOf(b.buffer).constructor,ArrayBuffer);}}\nlet origSpecies=Object.getOwnPropertyDescriptor(ArrayBuffer,Symbol.species);let modSpecies={get(){throw new Error(\"x\");}};\nfor(let ctor of typedArrayConstructors){let a=new ctor([3,1]);for(let ctor2 of typedArrayConstructors){Object.defineProperty(ArrayBuffer,Symbol.species,modSpecies);let b=new ctor2(a);Object.defineProperty(ArrayBuffer,Symbol.species,origSpecies);assert.sameValue(Object.getPrototypeOf(b).constructor,ctor2);assert.sameValue(Object.getPrototypeOf(b.buffer).constructor,ArrayBuffer);}}\ng.otherArrayBuffer=ArrayBuffer;g.eval(`\nvar origSpecies=Object.getOwnPropertyDescriptor(ArrayBuffer,Symbol.species);var modSpecies={get(){throw new Error(\"x\");}};\n`);\nfor(let ctor of typedArrayConstructors){let a=g.eval(`new ${ctor.name}([3,1]);`);for(let ctor2 of typedArrayConstructors){g.eval(`Object.defineProperty(ArrayBuffer,Symbol.species,modSpecies);`);let b=new ctor2(a);g.eval(`Object.defineProperty(ArrayBuffer,Symbol.species,origSpecies);`);assert.sameValue(Object.getPrototypeOf(b).constructor,ctor2);assert.sameValue(Object.getPrototypeOf(b.buffer).constructor,ArrayBuffer);}}").toOption.bind parse).isSome = true := by kernel_rfl



end JsProof.Test262.SmTypedWrap.Tests

#print axioms JsProof.Test262.SmTypedWrap.lex
#print axioms JsProof.Test262.SmTypedWrap.sectionText
#print axioms JsProof.Test262.SmTypedWrap.evalStart
#print axioms JsProof.Test262.SmTypedWrap.plain
#print axioms JsProof.Test262.SmTypedWrap.Substitution
#print axioms JsProof.Test262.SmTypedWrap.Substitution.code
#print axioms JsProof.Test262.SmTypedWrap.expand
#print axioms JsProof.Test262.SmTypedWrap.literal
#print axioms JsProof.Test262.SmTypedWrap.copy
#print axioms JsProof.Test262.SmTypedWrap.donor
#print axioms JsProof.Test262.SmTypedWrap.expect
#print axioms JsProof.Test262.SmTypedWrap.close
#print axioms JsProof.Test262.SmTypedWrap.define
#print axioms JsProof.Test262.SmTypedWrap.setup
#print axioms JsProof.Test262.SmTypedWrap.Program
#print axioms JsProof.Test262.SmTypedWrap.parse
#print axioms JsProof.Test262.SmTypedWrap.Attributes.original
#print axioms JsProof.Test262.SmTypedWrap.Attributes.initial
#print axioms JsProof.Test262.SmTypedWrap.Attributes.snapshot
#print axioms JsProof.Test262.SmTypedWrap.Attributes.method
#print axioms JsProof.Test262.SmTypedWrap.Attributes.withMethod
#print axioms JsProof.Test262.SmTypedWrap.Attributes.literal
#print axioms JsProof.Test262.SmTypedWrap.Attributes.stable
#print axioms JsProof.Test262.SmTypedWrap.Attributes.holder
#print axioms JsProof.Test262.SmTypedWrap.Attributes.poisoned
#print axioms JsProof.Test262.SmTypedWrap.Attributes.hook
#print axioms JsProof.Test262.SmTypedWrap.Attributes.replace
#print axioms JsProof.Test262.SmTypedWrap.Attributes.fail
#print axioms JsProof.Test262.SmTypedWrap.Attributes.Blocked
#print axioms JsProof.Test262.SmTypedWrap.Attributes.Saved
#print axioms JsProof.Test262.SmTypedWrap.Attributes.saved
#print axioms JsProof.Test262.SmTypedWrap.Attributes.Switched
#print axioms JsProof.Test262.SmTypedWrap.Attributes.applied
#print axioms JsProof.Test262.SmTypedWrap.Attributes.Cycle
#print axioms JsProof.Test262.SmTypedWrap.Attributes.cycle
#print axioms JsProof.Test262.SmTypedWrap.Program.input
#print axioms JsProof.Test262.SmTypedWrap.reads
#print axioms JsProof.Test262.SmTypedWrap.Read
#print axioms JsProof.Test262.SmTypedWrap.reads_iff
#print axioms JsProof.Test262.SmTypedWrap.inRealm
#print axioms JsProof.Test262.SmTypedWrap.Generated
#print axioms JsProof.Test262.SmTypedWrap.inRealm_iff
#print axioms JsProof.Test262.SmTypedWrap.checked
#print axioms JsProof.Test262.SmTypedWrap.Checked
#print axioms JsProof.Test262.SmTypedWrap.checked_iff
#print axioms JsProof.Test262.SmTypedWrap.Globals.other
#print axioms JsProof.Test262.SmTypedWrap.Globals.saved
#print axioms JsProof.Test262.SmTypedWrap.Globals.temp
#print axioms JsProof.Test262.SmTypedWrap.Globals.obj
#print axioms JsProof.Test262.SmTypedWrap.Globals.key0
#print axioms JsProof.Test262.SmTypedWrap.Globals.key1
#print axioms JsProof.Test262.SmTypedWrap.Globals.key2
#print axioms JsProof.Test262.SmTypedWrap.Globals.key3
#print axioms JsProof.Test262.SmTypedWrap.Globals.key4
#print axioms JsProof.Test262.SmTypedWrap.Globals.initial
#print axioms JsProof.Test262.SmTypedWrap.Globals.state
#print axioms JsProof.Test262.SmTypedWrap.Globals.varFields
#print axioms JsProof.Test262.SmTypedWrap.Globals.Written
#print axioms JsProof.Test262.SmTypedWrap.Globals.Reads
#print axioms JsProof.Test262.SmTypedWrap.Globals.Bound
#print axioms JsProof.Test262.SmTypedWrap.Globals.bindings
#print axioms JsProof.Test262.SmTypedWrap.scriptEngine
#print axioms JsProof.Test262.SmTypedWrap.executes
#print axioms JsProof.Test262.SmTypedWrap.disabled
#print axioms JsProof.Test262.SmTypedWrap.setupEffect
#print axioms JsProof.Test262.SmTypedWrap.modifyEffect
#print axioms JsProof.Test262.SmTypedWrap.Executed
#print axioms JsProof.Test262.SmTypedWrap.Evaluated
#print axioms JsProof.Test262.SmTypedWrap.evaluated
#print axioms JsProof.Test262.SmTypedWrap.createView
#print axioms JsProof.Test262.SmTypedWrap.Formed
#print axioms JsProof.Test262.SmTypedWrap.formed
#print axioms JsProof.Test262.SmTypedWrap.Phase
#print axioms JsProof.Test262.SmTypedWrap.Phase.generated
#print axioms JsProof.Test262.SmTypedWrap.During
#print axioms JsProof.Test262.SmTypedWrap.Transition
#print axioms JsProof.Test262.SmTypedWrap.One
#print axioms JsProof.Test262.SmTypedWrap.Donor
#print axioms JsProof.Test262.SmTypedWrap.donor_step
#print axioms JsProof.Test262.SmTypedWrap.phase
#print axioms JsProof.Test262.SmTypedWrap.approved
#print axioms JsProof.Test262.SmTypedWrap.Runs
#print axioms JsProof.Test262.SmTypedWrap.approved_iff
#print axioms JsProof.Test262.SmTypedWrap.execution_counts
#print axioms JsProof.Test262.SmTypedWrap.Pass
#print axioms JsProof.Test262.SmTypedWrap.verified
#print axioms JsProof.Test262.SmTypedWrap.Pass.replay

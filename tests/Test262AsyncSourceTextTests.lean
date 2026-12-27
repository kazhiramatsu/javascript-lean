import Test262AsyncSourceText
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncSourceText.Tests


def accepted (mode : Policy) (s : String) : Bool :=
  match lexAll s with
  | .ok ts =>
    match parse ts with
    | some p => checkFor mode p
    | none => false
  | _ => false


theorem staticGetter : accepted .source
    "let f=Object.getOwnPropertyDescriptor(class {static /*ignored*/ get f(){/*inner*/} /*gone*/},'f').get; assertToStringOrNativeFunction(f,'get f(){/*inner*/}');" =
    true := by kernel_rfl

theorem constructorLF : accepted .dynamic
    "let f=Function('a,b','c //ok',';');assertToStringOrNativeFunction(f,'function anonymous(a,b,c //ok\\n) {\\n;\\n}');" =
    true := by kernel_rfl

theorem retainsTrailingLineBreak : accepted .source
    "function f(x,y){;\r\n;}\rassertToStringOrNativeFunction(f,'function f(x,y){;\\r\\n;}');" =
    true := by kernel_rfl

theorem normalizedBreak : accepted .source
    "function f(x,y){;\r\n;}\rassertToStringOrNativeFunction(f,'function f(x,y){;\\n;}');" =
    false := by kernel_rfl

theorem onlyRecordedComments : accepted .source
    "let f={/*omit*/f(){/*keep*/}}.f;assertToStringOrNativeFunction(f,'f(){}');" =
    false := by kernel_rfl

theorem noNativeFallback : accepted .source
    "let f={f(){}}.f;assertToStringOrNativeFunction(f,'function f() { [native code] }');" =
    false := by kernel_rfl

theorem wrongPrototype : accepted .source
    "let f=class{static f(){}}.prototype.f;assertToStringOrNativeFunction(f,'f(){}');" =
    false := by kernel_rfl

theorem wrongProperty : accepted .source
    "let f={f(){}}.h;assertToStringOrNativeFunction(f,'f(){}');" =
    false := by kernel_rfl

theorem wrongField : accepted .source
    "let f=Object.getOwnPropertyDescriptor({get f(){}},'f').set;assertToStringOrNativeFunction(f,'get f(){}');" =
    false := by kernel_rfl

theorem wrongBrand : accepted .source
    "class C{#f(){}static assert(expected){assertToStringOrNativeFunction(this.#f,expected);}}C.assert('#f(){}');" =
    false := by kernel_rfl

theorem namedConstructor : accepted .source
    "class A extends B{constructor(){;}m(){}}assertToStringOrNativeFunction(A,'class A extends B{constructor(){;}m(){}}');function B(){}" =
    true := by kernel_rfl

theorem ctorBodyAlone : accepted .source
    "class A extends B{constructor(){;}m(){}}assertToStringOrNativeFunction(A,'constructor(){;}');function B(){}" =
    false := by kernel_rfl

theorem expressionASI : accepted .source
    "let f=function* F(x,y){;;}\nlet g=function*(x,y){;;}\nassertToStringOrNativeFunction(f,'function* F(x,y){;;}');assertToStringOrNativeFunction(g,'function*(x,y){;;}');" =
    true := by kernel_rfl

theorem missingSeparator : accepted .source
    "let f=function* F(x,y){;;} let g=function*(x,y){;;}\nassertToStringOrNativeFunction(f,'function* F(x,y){;;}');assertToStringOrNativeFunction(g,'function*(x,y){;;}');" =
    false := by kernel_rfl

theorem asyncLineBreak : accepted .source
    "let f={async /*\n*/ f(){}}.f;assertToStringOrNativeFunction(f,'async /*\\n*/ f(){}');" =
    false := by kernel_rfl

theorem extraComparison : accepted .source
    "let f={f(){}}.f;assertToStringOrNativeFunction(f,'f(){}');assertToStringOrNativeFunction(f,'f(){}');" =
    false := by kernel_rfl

theorem trailingSideEffect : accepted .source
    "let f={f(){}}.f;assertToStringOrNativeFunction(f,'f(){}');f();" =
    false := by kernel_rfl

theorem rejectsCrossBoundaryComment : accepted .dynamic
    "let f=Function('a,b','c /*','*/;');assertToStringOrNativeFunction(f,'function anonymous(a,b,c /*\\n) {\\n*/;\\n}');" =
    false := by kernel_rfl

theorem sourceOnlyRejectsConstruction : accepted .source
    "let f=Function('a,b','c',';');assertToStringOrNativeFunction(f,'function anonymous(a,b,c\\n) {\\n;\\n}');" =
    false := by kernel_rfl

theorem escapedSpelling : accepted .source
    "function \\u0061(\\u0062,\\u0063){\\u0062=\\u0063;return b;}assertToStringOrNativeFunction(a,'function \\\\u0061(\\\\u0062,\\\\u0063){\\\\u0062=\\\\u0063;return b;}');" =
    true := by kernel_rfl

theorem escapedAdjacency : accepted .source
    "function\\u0061(\\u0062,\\u0063){\\u0062=\\u0063;return b;}assertToStringOrNativeFunction(a,'function\\\\u0061(\\\\u0062,\\\\u0063){\\\\u0062=\\\\u0063;return b;}');" =
    false := by kernel_rfl

end JsProof.Test262.AsyncSourceText.Tests

#print axioms JsProof.Test262.AsyncSourceText.readUnit
#print axioms JsProof.Test262.AsyncSourceText.Token
#print axioms JsProof.Test262.AsyncSourceText.Tokens
#print axioms JsProof.Test262.AsyncSourceText.Stream
#print axioms JsProof.Test262.AsyncSourceText.Token.render
#print axioms JsProof.Test262.AsyncSourceText.Stream.render
#print axioms JsProof.Test262.AsyncSourceText.prepend
#print axioms JsProof.Test262.AsyncSourceText.used
#print axioms JsProof.Test262.AsyncSourceText.scan
#print axioms JsProof.Test262.AsyncSourceText.Scanned
#print axioms JsProof.Test262.AsyncSourceText.scan_sound
#print axioms JsProof.Test262.AsyncSourceText.lexAll
#print axioms JsProof.Test262.AsyncSourceText.lex_lossless
#print axioms JsProof.Test262.AsyncSourceText.capture
#print axioms JsProof.Test262.AsyncSourceText.captured
#print axioms JsProof.Test262.AsyncSourceText.source_bounds
#print axioms JsProof.Test262.AsyncSourceText.units
#print axioms JsProof.Test262.AsyncSourceText.Flavor
#print axioms JsProof.Test262.AsyncSourceText.Flavor.intro
#print axioms JsProof.Test262.AsyncSourceText.Dynamic
#print axioms JsProof.Test262.AsyncSourceText.Dynamic.parameters
#print axioms JsProof.Test262.AsyncSourceText.Dynamic.block
#print axioms JsProof.Test262.AsyncSourceText.Dynamic.source
#print axioms JsProof.Test262.AsyncSourceText.compile
#print axioms JsProof.Test262.AsyncSourceText.Dynamic.valid
#print axioms JsProof.Test262.AsyncSourceText.Place
#print axioms JsProof.Test262.AsyncSourceText.Slot
#print axioms JsProof.Test262.AsyncSourceText.Address
#print axioms JsProof.Test262.AsyncSourceText.Definition
#print axioms JsProof.Test262.AsyncSourceText.Definition.source
#print axioms JsProof.Test262.AsyncSourceText.Definition.available
#print axioms JsProof.Test262.AsyncSourceText.stringify
#print axioms JsProof.Test262.AsyncSourceText.stringify_iff
#print axioms JsProof.Test262.AsyncSourceText.method_iff
#print axioms JsProof.Test262.AsyncSourceText.dynamic_iff
#print axioms JsProof.Test262.AsyncSourceText.Binding
#print axioms JsProof.Test262.AsyncSourceText.Assertion
#print axioms JsProof.Test262.AsyncSourceText.Program
#print axioms JsProof.Test262.AsyncSourceText.verify
#print axioms JsProof.Test262.AsyncSourceText.Observed
#print axioms JsProof.Test262.AsyncSourceText.verify_iff
#print axioms JsProof.Test262.AsyncSourceText.Observed.counts
#print axioms JsProof.Test262.AsyncSourceText.Observed.each
#print axioms JsProof.Test262.AsyncSourceText.check
#print axioms JsProof.Test262.AsyncSourceText.Success
#print axioms JsProof.Test262.AsyncSourceText.check_iff
#print axioms JsProof.Test262.AsyncSourceText.take
#print axioms JsProof.Test262.AsyncSourceText.tight
#print axioms JsProof.Test262.AsyncSourceText.literal
#print axioms JsProof.Test262.AsyncSourceText.claim
#print axioms JsProof.Test262.AsyncSourceText.claims
#print axioms JsProof.Test262.AsyncSourceText.finish
#print axioms JsProof.Test262.AsyncSourceText.asyncStart
#print axioms JsProof.Test262.AsyncSourceText.ordinaryHeader
#print axioms JsProof.Test262.AsyncSourceText.standard
#print axioms JsProof.Test262.AsyncSourceText.declaration
#print axioms JsProof.Test262.AsyncSourceText.endExpression
#print axioms JsProof.Test262.AsyncSourceText.expression
#print axioms JsProof.Test262.AsyncSourceText.arrow
#print axioms JsProof.Test262.AsyncSourceText.arrows
#print axioms JsProof.Test262.AsyncSourceText.separated
#print axioms JsProof.Test262.AsyncSourceText.escaped
#print axioms JsProof.Test262.AsyncSourceText.creationStart
#print axioms JsProof.Test262.AsyncSourceText.creation
#print axioms JsProof.Test262.AsyncSourceText.simpleName
#print axioms JsProof.Test262.AsyncSourceText.simpleKey
#print axioms JsProof.Test262.AsyncSourceText.computed
#print axioms JsProof.Test262.AsyncSourceText.property
#print axioms JsProof.Test262.AsyncSourceText.Installed
#print axioms JsProof.Test262.AsyncSourceText.modifier
#print axioms JsProof.Test262.AsyncSourceText.install
#print axioms JsProof.Test262.AsyncSourceText.classHome
#print axioms JsProof.Test262.AsyncSourceText.classBody
#print axioms JsProof.Test262.AsyncSourceText.declared
#print axioms JsProof.Test262.AsyncSourceText.inlineObject
#print axioms JsProof.Test262.AsyncSourceText.descriptorStart
#print axioms JsProof.Test262.AsyncSourceText.receiver
#print axioms JsProof.Test262.AsyncSourceText.descriptorEnd
#print axioms JsProof.Test262.AsyncSourceText.select
#print axioms JsProof.Test262.AsyncSourceText.access
#print axioms JsProof.Test262.AsyncSourceText.boundClass
#print axioms JsProof.Test262.AsyncSourceText.classMembers
#print axioms JsProof.Test262.AsyncSourceText.inlineMembers
#print axioms JsProof.Test262.AsyncSourceText.members
#print axioms JsProof.Test262.AsyncSourceText.computedMembers
#print axioms JsProof.Test262.AsyncSourceText.classForm
#print axioms JsProof.Test262.AsyncSourceText.classChain
#print axioms JsProof.Test262.AsyncSourceText.extendsFunction
#print axioms JsProof.Test262.AsyncSourceText.extendsClass
#print axioms JsProof.Test262.AsyncSourceText.classes
#print axioms JsProof.Test262.AsyncSourceText.privateCall
#print axioms JsProof.Test262.AsyncSourceText.parseTokens
#print axioms JsProof.Test262.AsyncSourceText.parse
#print axioms JsProof.Test262.AsyncSourceText.Policy
#print axioms JsProof.Test262.AsyncSourceText.Definition.dynamicCode
#print axioms JsProof.Test262.AsyncSourceText.hasDynamic
#print axioms JsProof.Test262.AsyncSourceText.policy
#print axioms JsProof.Test262.AsyncSourceText.checkFor
#print axioms JsProof.Test262.AsyncSourceText.Pass
#print axioms JsProof.Test262.AsyncSourceText.pass
#print axioms JsProof.Test262.AsyncSourceText.Pass.replay
#print axioms JsProof.Test262.AsyncSourceText.Pass.observed
#print axioms JsProof.Test262.AsyncSourceText.hasDynamic_member
#print axioms JsProof.Test262.AsyncSourceText.source_policy
#print axioms JsProof.Test262.AsyncSourceText.Tests.staticGetter
#print axioms JsProof.Test262.AsyncSourceText.Tests.constructorLF
#print axioms JsProof.Test262.AsyncSourceText.Tests.retainsTrailingLineBreak
#print axioms JsProof.Test262.AsyncSourceText.Tests.normalizedBreak
#print axioms JsProof.Test262.AsyncSourceText.Tests.onlyRecordedComments
#print axioms JsProof.Test262.AsyncSourceText.Tests.noNativeFallback
#print axioms JsProof.Test262.AsyncSourceText.Tests.wrongPrototype
#print axioms JsProof.Test262.AsyncSourceText.Tests.wrongProperty
#print axioms JsProof.Test262.AsyncSourceText.Tests.wrongField
#print axioms JsProof.Test262.AsyncSourceText.Tests.wrongBrand
#print axioms JsProof.Test262.AsyncSourceText.Tests.namedConstructor
#print axioms JsProof.Test262.AsyncSourceText.Tests.ctorBodyAlone
#print axioms JsProof.Test262.AsyncSourceText.Tests.expressionASI
#print axioms JsProof.Test262.AsyncSourceText.Tests.missingSeparator
#print axioms JsProof.Test262.AsyncSourceText.Tests.asyncLineBreak
#print axioms JsProof.Test262.AsyncSourceText.Tests.extraComparison
#print axioms JsProof.Test262.AsyncSourceText.Tests.trailingSideEffect
#print axioms JsProof.Test262.AsyncSourceText.Tests.rejectsCrossBoundaryComment
#print axioms JsProof.Test262.AsyncSourceText.Tests.sourceOnlyRejectsConstruction
#print axioms JsProof.Test262.AsyncSourceText.Tests.escapedSpelling
#print axioms JsProof.Test262.AsyncSourceText.Tests.escapedAdjacency

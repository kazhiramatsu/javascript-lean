import Test262ClassGrammarFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Grammar.all_bound
#print axioms JsProof.Test262.Classes.Grammar.Program.check
#print axioms JsProof.Test262.Classes.Grammar.Program.run
#print axioms JsProof.Test262.Classes.Grammar.Pass
#print axioms JsProof.Test262.Classes.Grammar.Program.Success
#print axioms JsProof.Test262.Classes.Grammar.parse
#print axioms JsProof.Test262.Classes.Grammar.lexAll
#print axioms JsProof.Test262.Classes.Grammar.Declaration.Fresh
#print axioms JsProof.Test262.Classes.Grammar.Declaration.Bound
#print axioms JsProof.Test262.Classes.Grammar.Program.valid
#print axioms JsProof.Test262.Classes.Grammar.permitted
#print axioms JsProof.Test262.Classes.Grammar.Entry.pair
#print axioms JsProof.Test262.Classes.Grammar.descriptor
#print axioms JsProof.Test262.Classes.Grammar.Probe
#print axioms JsProof.Test262.Classes.Grammar.Observed
#print axioms JsProof.Test262.Classes.Grammar.Loaded
#print axioms JsProof.Test262.Classes.Grammar.splitBind
#print axioms JsProof.Test262.Classes.Grammar.placed
#print axioms JsProof.Test262.Classes.Grammar.Declaration.binding
#print axioms JsProof.Test262.Classes.Grammar.Declaration.created
#print axioms JsProof.Test262.Classes.Grammar.evaluated
#print axioms JsProof.Test262.Classes.Grammar.loaded
#print axioms JsProof.Test262.Classes.Grammar.accessor_hidden
#print axioms JsProof.Test262.Classes.Grammar.verified
#print axioms JsProof.Test262.Classes.Grammar.Probe.deleted
#print axioms JsProof.Test262.Classes.Grammar.observed
#print axioms JsProof.Test262.Classes.Grammar.checked
#print axioms JsProof.Test262.Classes.Grammar.Checked.count
#print axioms JsProof.Test262.Classes.Grammar.Program.success
#print axioms JsProof.Test262.Classes.Grammar.Program.Success.first
#print axioms JsProof.Test262.Classes.Grammar.pass
#print axioms JsProof.Test262.Classes.Grammar.permitted_pair
#print axioms JsProof.Test262.Classes.Grammar.permitted_accessor
#print axioms JsProof.Test262.Classes.Grammar.permitted_static
#print axioms JsProof.Test262.Classes.Grammar.permitted_named
#print axioms JsProof.Test262.Classes.Grammar.distinct_named
#print axioms JsProof.Test262.Classes.Grammar.accessors
#print axioms JsProof.Test262.Classes.Grammar.private_pair
#print axioms JsProof.Test262.Classes.Grammar.pending_instance
#print axioms JsProof.Test262.Classes.Grammar.pending_static
#print axioms JsProof.Test262.Classes.Grammar.Loaded.at_class
#print axioms JsProof.Test262.Classes.Grammar.Program.Success.each

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check p.usesHelper)

-- Successful definitions and assertions.
example : accepted "class C{x;}" = true := by kernel_rfl
example : accepted "var C=class{constructor(){} static constructor(){}};assert.notSameValue(C.constructor,C.prototype.constructor);" = true := by kernel_rfl
example : accepted "class C{get\n *x(){}}assert(new C().hasOwnProperty(\"get\"));assert(C.prototype.hasOwnProperty(\"x\"));" = true := by kernel_rfl
example : accepted "class C{static set// comment\n *x(a){}}assert(C.hasOwnProperty(\"set\"));assert(C.prototype.hasOwnProperty(\"x\"));" = true := by kernel_rfl
example : accepted "class C{get #x(){} set #x(y){} static *#prototype(){}}" = true := by kernel_rfl
example : accepted "class C{constructor(){class B{#m(){}}} #m(){}}" = true := by kernel_rfl
example : accepted "class C{get prototype(){return 5;} set prototype(v){}}assert.sameValue(C.prototype.prototype,5);verifyProperty(C.prototype,\"prototype\",{enumerable:false,configurable:true,});" = true := by kernel_rfl
example : accepted "class C{*prototype(){}}verifyProperty(C.prototype,\"prototype\",{writable:true,enumerable:false,configurable:true,});" = true := by kernel_rfl
example : accepted "class C{a\r\nb\n#x\n#y}assert(new C().hasOwnProperty(\"b\"));" = true := by kernel_rfl
example : accepted "class C{℘=4; x‌=5; x‍=6;}assert(new C().hasOwnProperty(\"℘\"));assert(new C().hasOwnProperty(\"x‌\"));assert(new C().hasOwnProperty(\"x‍\"));" = true := by kernel_rfl
example : accepted "class C{\\u2118; ZW_\\u200C; #\\u{6F};}assert(new C().hasOwnProperty(\"℘\"));assert(new C().hasOwnProperty(\"ZW_‌\"));" = true := by kernel_rfl
example : accepted "class C{static get #m(){} static set #m(x){} #x; x;}" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class C{static x;}assert(new C().hasOwnProperty(\"x\"));" = false := by kernel_rfl
example : accepted "class C{x;}assert(C.prototype.hasOwnProperty(\"x\"));" = false := by kernel_rfl
example : accepted "class C{#x=2;}assert(new C().hasOwnProperty(\"x\"));" = false := by kernel_rfl
example : accepted "class C{get prototype(){return 3;}}assert.sameValue(C.prototype.prototype,4);" = false := by kernel_rfl
example : accepted "class C{prototype(){}}assert.sameValue(C.prototype.prototype,C.prototype);" = false := by kernel_rfl
example : accepted "class C{get prototype(){return 3;}}verifyProperty(C.prototype,\"prototype\",{writable:true,enumerable:false,configurable:true,});" = false := by kernel_rfl
example : accepted "class C{y(){}}verifyProperty(C.prototype,\"prototype\",{writable:true,enumerable:false,configurable:true,});" = false := by kernel_rfl
example : accepted "class C{static constructor(){}}assert.sameValue(C.constructor,C.prototype.constructor);" = false := by kernel_rfl
example : accepted "class C{x;}assert.notSameValue(C.prototype,C.prototype);" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class C{constructor(){} constructor(){}}" = false := by kernel_rfl
example : accepted "class C{get constructor(){}}" = false := by kernel_rfl
example : accepted "class C{* constructor(){}}" = false := by kernel_rfl
example : accepted "class C{constructor=1;}" = false := by kernel_rfl
example : accepted "class C{static constructor;}" = false := by kernel_rfl
example : accepted "class C{static prototype(){}}" = false := by kernel_rfl
example : accepted "class C{static get prototype(){}}" = false := by kernel_rfl
example : accepted "class C{static prototype;}" = false := by kernel_rfl
example : accepted "class C{#constructor;}" = false := by kernel_rfl
example : accepted "class C{#a;#a;}" = false := by kernel_rfl
example : accepted "class C{static #x; #x;}" = false := by kernel_rfl
example : accepted "class C{get #a(){} static set #a(y){}}" = false := by kernel_rfl
example : accepted "class C{get #x(){} get #x(){}}" = false := by kernel_rfl
example : accepted "class C{get #x(){} set #x(a){} set #x(b){}}" = false := by kernel_rfl
example : accepted "class C{get *a(){}}" = false := by kernel_rfl
example : accepted "class C{x=1\n *a(){}}" = false := by kernel_rfl
example : accepted "class C{x y;}" = false := by kernel_rfl
example : accepted "class C{#x #y;}" = false := by kernel_rfl
example : accepted "class C{get a(x){}}" = false := by kernel_rfl
example : accepted "class C{set a(){}}" = false := by kernel_rfl
example : accepted "class C{# x;}" = false := by kernel_rfl
example : accepted "class C{x=01;}" = false := by kernel_rfl
example : accepted "class C{x=1y;}" = false := by kernel_rfl
example : accepted "class C{#\\u{6F};#o;}" = false := by kernel_rfl
example : accepted "class C{\\u200D;}" = false := by kernel_rfl
example : accepted "class C{#\\u200C;}" = false := by kernel_rfl
example : accepted "class C{#\\u2118;#℘;}" = false := by kernel_rfl
example : accepted "class C{#x=1; #x(){}}" = false := by kernel_rfl
example : accepted "class C{x;} class C{y;}" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "" = false := by kernel_rfl
example : accepted "class C{}" = false := by kernel_rfl
example : accepted "var C=class{};" = false := by kernel_rfl
example : accepted "class C{static{}}" = false := by kernel_rfl
example : accepted "class C{foo() {throw 3;}}" = false := by kernel_rfl
example : accepted "class C{ get x(){return\n42;} }" = false := by kernel_rfl
example : accepted "class C{ x=1/*\n*/y; }" = false := by kernel_rfl
example : accepted "class C{ x; x; }" = false := by kernel_rfl
example : accepted "class C{ hasOwnProperty(){} }" = false := by kernel_rfl
example : accepted "class C{constructor(){class X{#x(){}}}}assert(new C().hasOwnProperty(\"y\"));" = false := by kernel_rfl
example : accepted "class C{static x;} foo();" = false := by kernel_rfl
example : accepted "class C{#x;}//\u2028throw 1;" = false := by kernel_rfl
example : accepted "class C{[expr](){} }" = false := by kernel_rfl
example : accepted "class C{constructor(x){}}" = false := by kernel_rfl
example : accepted "class C{constructor(){class X{#constructor(){}}}}" = false := by kernel_rfl
example : accepted "class C{#m(){} }assert(m);" = false := by kernel_rfl
example : accepted "class C{static prototype=1;}" = false := by kernel_rfl


def supports (source : String) (helper : Bool) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any fun p => p.check helper

theorem escaped_key :
    lexAll "class C{\\u2118;#\\u{6F};}" = lexAll "class C{℘;#o;}" := by kernel_rfl

theorem unicode_units : nameKey "℘" = some (.string [0x2118]) := by kernel_rfl

theorem hidden_alias : accepted "class C{#\\u2118;#℘;}" = false := by kernel_rfl

theorem joiner_continuation : accepted "class C{a\\u200D;}" = true := by kernel_rfl

theorem joiner_not_leading : accepted "class C{\\u200D;}" = false := by kernel_rfl

theorem helper_mismatch : supports "class C{prototype(){}}verifyProperty(C.prototype,'prototype',{writable:true,enumerable:false,configurable:true});" false = false := by kernel_rfl

theorem standard_declaration : supports "class C{x; y;}" true = false := by kernel_rfl

theorem declaration_checked : supports "class C{x; y;}" false = true := by kernel_rfl

#print axioms JsProof.Test262.Classes.Grammar.Tests.escaped_key
#print axioms JsProof.Test262.Classes.Grammar.Tests.unicode_units
#print axioms JsProof.Test262.Classes.Grammar.Tests.hidden_alias
#print axioms JsProof.Test262.Classes.Grammar.Tests.joiner_continuation
#print axioms JsProof.Test262.Classes.Grammar.Tests.joiner_not_leading
#print axioms JsProof.Test262.Classes.Grammar.Tests.helper_mismatch
#print axioms JsProof.Test262.Classes.Grammar.Tests.standard_declaration
#print axioms JsProof.Test262.Classes.Grammar.Tests.declaration_checked

end Tests
end JsProof.Test262.Classes.Grammar

import TestNegativeModules
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.Negative.ModuleErrors
#print axioms JsProof.Test262.Negative.ModuleErrors.wellFormed
#print axioms JsProof.Test262.Negative.ModuleErrors.wellFormed_iff
#print axioms JsProof.Test262.Negative.ModuleErrors.occurs_iff
#print axioms JsProof.Test262.Negative.ModuleErrors.distinct_iff
#print axioms JsProof.Test262.Negative.ModuleErrors.index_iff
#print axioms JsProof.Test262.Negative.ModuleErrors.duplicate_export
#print axioms JsProof.Test262.Negative.ModuleErrors.positioned_iff
#print axioms JsProof.Test262.Negative.ModuleErrors.writable_iff
#print axioms JsProof.Test262.Negative.ModuleErrors.Allowed.checked
#print axioms JsProof.Test262.Negative.ModuleErrors.scan
#print axioms JsProof.Test262.Negative.ModuleErrors.scan_sound
#print axioms JsProof.Test262.Negative.ModuleErrors.items_complete
#print axioms JsProof.Test262.Negative.ModuleErrors.table_complete
#print axioms JsProof.Test262.Negative.ModuleErrors.check
#print axioms JsProof.Test262.Negative.ModuleErrors.Isolated.scanned
#print axioms JsProof.Test262.Negative.ModuleErrors.Isolated.indexed
#print axioms JsProof.Test262.Negative.ModuleErrors.Permitted.index
#print axioms JsProof.Test262.Negative.ModuleErrors.explains
#print axioms JsProof.Test262.Negative.ModuleErrors.sound
#print axioms JsProof.Test262.Negative.ModuleErrors.rejects_sound
#print axioms JsProof.Test262.Negative.ModuleErrors.SyntaxError.excludes
#print axioms JsProof.Test262.Negative.ModuleErrors.control
example : check "export default \\u0061sync\nfunction f(){}" = none := by rfl
example : check "export default async function f() {}" = none := by rfl
example : check "async () => class { [await key] = 1 };" = none := by rfl
example : check "async () => class { x = async () => await 1 };" = none := by rfl
example : check "async () => class { x = 1; await() {} };" = none := by rfl
example : check "class C { await; }" = none := by rfl
example : check "var a; var a; $DONOTEVALUATE();" = none := by rfl
example : check "" = none := by rfl
example : check "// module\n" = none := by rfl
example : check "export {};" = none := by rfl
example : check "export default 1;" = none := by rfl
example : check "export default function f() {}" = none := by rfl
example : check "export default function*(){}" = none := by rfl
example : check "export default class X{}; export {X};" = none := by rfl
example : check "export default function(){} (1);" = none := by rfl
example : check "export default await null;" = none := by rfl
example : check "export default await\nnull;" = none := by rfl
example : check "export default await/*\n*/null;" = none := by rfl
example : check "export default typeof null;" = none := by rfl
example : check "export default void null;" = none := by rfl
example : check "export default new null;" = none := by rfl
example : check "const value = await null;" = none := by rfl
example : check "var value = typeof null;" = none := by rfl
example : check "let x = await\nnull;" = none := by rfl
example : check "export default null\nnull;" = none := by rfl
example : check "export {}\nnull;" = none := by rfl
example : check "export * from \"m\"\nnull;" = none := by rfl
example : check "export {x}; var x;" = none := by rfl
example : check "export {x}; function x() {}" = none := by rfl
example : check "export {x}; const x = 1;" = none := by rfl
example : check "export {x}; class x {}" = none := by rfl
example : check "export {x}; import {x} from \"m\";" = none := by rfl
example : check "var x; var x; export {x};" = none := by rfl
example : check "var x; export {x as y}; export {x as z};" = none := by rfl
example : check "export {missing} from \"m\";" = none := by rfl
example : check "export * from \"m\"; export * from \"n\";" = none := by rfl
example : check "export * as x from \"m\"; export * as y from \"m\";" = none := by rfl
example : check "import {eval as x} from \"m\"; export {x as arguments};" = none := by rfl
example : check "import {await as ok} from \"m\";" = none := by rfl
example : check "import {x, y as z} from \"m\";" = none := by rfl
example : check "import * as lib from \"m\"; export {lib};" = none := by rfl
example : check "import \"m\" with { type: \"json\" }; import \"n\" with {type: \"json\"};" = none := by rfl
example : check "import \"m\" with { \"x\": \"foo\", \"X\": \"bar\" };" = none := by rfl
example : check "import \"\\uD83D\";" = none := by rfl
example : check "export { \"\\uD83D\\uDE00\" as \"smile\" } from \"m\";" = none := by rfl
example : check "export { \"🌙\" as \"\\u{1F319}\" } from \"m\";" = none := by rfl
example : check "var x; export {x as \"\\uD83C\\uDF19\"};" = none := by rfl
example : check "var x; export {x as \"é\"}; export {x as \"e\\u0301\"};" = none := by rfl
example : check "class C { await(){} }" = none := by rfl
example : check "class C { static await; }" = none := by rfl
example : check "class C { #x; m(){ this.#x; } }" = none := by rfl
example : check "class C { m(){ import(\"m\"); } }" = none := by rfl
example : check "function f(){ return import.meta; }" = none := by rfl
example : check "function f(){ return import(\"m\"); }" = none := by rfl
example : check "{ import(\"m\"); }" = none := by rfl
example : check "if(false) import(\"m\");" = none := by rfl
example : check "if(false) {} export default null;" = none := by rfl
example : check "while(false); import x from \"m\";" = none := by rfl
example : check "try{}catch(e){} export default null;" = none := by rfl
example : check "test: {} export default null;" = none := by rfl
example : check "({import(){}, export(){}});" = none := by rfl
example : check "({import:42, export:0});" = none := by rfl
example : check "for (;;) { break; } export default null;" = none := by rfl
example : check "while (false) { break\nx; }" = none := by rfl
example : check "while (false) { continue/*\n*/x; }" = none := by rfl
example : check "class C { static { import(\"m\"); } }" = none := by rfl
example : check "import.meta;" = none := by rfl
example : check "import.meta.url = \"x\";" = none := by rfl
example : check "import.meta.x++;" = none := by rfl
example : check "import.meta\n++x;" = none := by rfl
example : check "for (import.meta.x of []){}" = none := by rfl
example : check "[import.meta.x] = [];" = none := by rfl
example : check "({a: import.meta.x} = {});" = none := by rfl
example : check "async function f(){await 1;}" = none := by rfl
example : check "await 1;" = none := by rfl
example : check "await null;" = none := by rfl
example : check "(await 1).x = 1;" = none := by rfl
example : check "for (await using x of []) { var y; }" = none := by rfl
example : check "export default (null, null);" = none := by rfl
example : check "export {}\n\\u0066rom\n\"m\";" = none := by rfl
example : check "export {a}; const a = () => true;" = none := by rfl
example : SyntaxError "export default \\u0061sync function f() {}" := rejects_sound (by rfl)
example : SyntaxError "export default as\\u0079nc/**/function f(){}" := rejects_sound (by rfl)
example : SyntaxError "async () => class { [await] = 1 };" := rejects_sound (by rfl)
example : SyntaxError "async () => class { x = await };" := rejects_sound (by rfl)
example : SyntaxError "async () => class { x = await 1 };" := rejects_sound (by rfl)
example : SyntaxError "function f(){ await; }" := rejects_sound (by rfl)
example : SyntaxError "export var a, a; $DONOTEVALUATE();" := rejects_sound (by rfl)
example : SyntaxError "const a=1; export {a,a}; $DONOTEVALUATE();" := rejects_sound (by rfl)
example : SyntaxError "class await {}" := rejects_sound (by rfl)
example : SyntaxError "class aw\\u0061it {}" := rejects_sound (by rfl)
example : SyntaxError "var C = class await {};" := rejects_sound (by rfl)
example : SyntaxError "var C=class \\u0061wait {};" := rejects_sound (by rfl)
example : SyntaxError "await: 1;" := rejects_sound (by rfl)
example : SyntaxError "aw\\u0061it: 1;" := rejects_sound (by rfl)
example : SyntaxError "var await;" := rejects_sound (by rfl)
example : SyntaxError "var public;" := rejects_sound (by rfl)
example : SyntaxError "var eval;" := rejects_sound (by rfl)
example : SyntaxError "let arguments;" := rejects_sound (by rfl)
example : SyntaxError "import {x as eval} from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "import {arguments} from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "import {x,y as x} from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "import {x} from \"a\"; import {x} from \"b\";" := rejects_sound (by rfl)
example : SyntaxError "import {x} from \"a\"; var x;" := rejects_sound (by rfl)
example : SyntaxError "var f; function f(){}" := rejects_sound (by rfl)
example : SyntaxError "function f(){} async function* f(){}" := rejects_sound (by rfl)
example : SyntaxError "class A{} export default function A(){}" := rejects_sound (by rfl)
example : SyntaxError "let x; var x;" := rejects_sound (by rfl)
example : SyntaxError "var x; const x=0;" := rejects_sound (by rfl)
example : SyntaxError "function f(){} function f(){}" := rejects_sound (by rfl)
example : SyntaxError "var x,y; export {x as z, y as z};" := rejects_sound (by rfl)
example : SyntaxError "var x; export {x}; export {x};" := rejects_sound (by rfl)
example : SyntaxError "export {Object};" := rejects_sound (by rfl)
example : SyntaxError "export {absent};" := rejects_sound (by rfl)
example : SyntaxError "export default 1; export default 2;" := rejects_sound (by rfl)
example : SyntaxError "var x; export {x as default}; export * as default from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "export * as K from \"m\"; export * as K from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "export {\"x\" as \"y\"}\nfunction x(){}" := rejects_sound (by rfl)
example : SyntaxError "export {x as \"\\uD800\"}; var x;" := rejects_sound (by rfl)
example : SyntaxError "export {\"\\uDFFF\" as x} from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "export {\"\\uD800\\uD800\"} from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "import {\"\\uD800\" as input} from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "export {\"🌙\" as x} from \"a\"; export {\"☿\" as \"\\u0078\"} from \"b\";" := rejects_sound (by rfl)
example : SyntaxError "var x; export {x as \"🌙\"}; export {x as \"\\uD83C\\uDF19\"};" := rejects_sound (by rfl)
example : SyntaxError "import \"m\" with {type:\"json\",\"typ\\u0065\":\"\"};" := rejects_sound (by rfl)
example : SyntaxError "export * from \"m\" with {\"x\":\"a\",x:\"b\"};" := rejects_sound (by rfl)
example : SyntaxError "import {x \\u0061s y} from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "export * \\u0061s ns from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "export {} \\u0066rom \"m\";" := rejects_sound (by rfl)
example : SyntaxError "export d\\u0065fault 1;" := rejects_sound (by rfl)
example : SyntaxError "export default null null;" := rejects_sound (by rfl)
example : SyntaxError "export {} /*same*/ null;" := rejects_sound (by rfl)
example : SyntaxError "export {x} from \"m\" null;" := rejects_sound (by rfl)
example : SyntaxError "export default var x;" := rejects_sound (by rfl)
example : SyntaxError "export default null, null;" := rejects_sound (by rfl)
example : SyntaxError "export default function() {}();" := rejects_sound (by rfl)
example : SyntaxError "export default function*(){}();" := rejects_sound (by rfl)
example : SyntaxError "function f(){ import v from \"m\"; }" := rejects_sound (by rfl)
example : SyntaxError "{ export default 1; }" := rejects_sound (by rfl)
example : SyntaxError "class C { f(){export default 1;} }" := rejects_sound (by rfl)
example : SyntaxError "if(false) import x from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "while(false) export default 1;" := rejects_sound (by rfl)
example : SyntaxError "if(true) {} else import x from \"m\";" := rejects_sound (by rfl)
example : SyntaxError "f: export default null;" := rejects_sound (by rfl)
example : SyntaxError "for(;;) export default null;" := rejects_sound (by rfl)
example : SyntaxError "switch(1){case 0: import x from \"m\";}" := rejects_sound (by rfl)
example : SyntaxError "try{}finally{export default null;}" := rejects_sound (by rfl)
example : SyntaxError "function f(){await 1;}" := rejects_sound (by rfl)
example : SyntaxError "function f(x=await 1){}" := rejects_sound (by rfl)
example : SyntaxError "\\u0061wait 0;" := rejects_sound (by rfl)
example : SyntaxError "new await;" := rejects_sound (by rfl)
example : SyntaxError "await;" := rejects_sound (by rfl)
example : SyntaxError "return;" := rejects_sound (by rfl)
example : SyntaxError "super;" := rejects_sound (by rfl)
example : SyntaxError "new.target;" := rejects_sound (by rfl)
example : SyntaxError "yield;" := rejects_sound (by rfl)
example : SyntaxError "?" := rejects_sound (by rfl)
example : SyntaxError "<!--" := rejects_sound (by rfl)
example : SyntaxError "-->" := rejects_sound (by rfl)
example : SyntaxError "1++;" := rejects_sound (by rfl)
example : SyntaxError "import.meta = 1;" := rejects_sound (by rfl)
example : SyntaxError "import.meta++;" := rejects_sound (by rfl)
example : SyntaxError "[...import.meta] = [];" := rejects_sound (by rfl)
example : SyntaxError "({x:import.meta}={});" := rejects_sound (by rfl)
example : SyntaxError "for(import.meta in {}){}" := rejects_sound (by rfl)
example : SyntaxError "for(import.meta of []){}" := rejects_sound (by rfl)
example : SyntaxError "im\\u0070ort.meta;" := rejects_sound (by rfl)
example : SyntaxError "import.m\\u0065ta;" := rejects_sound (by rfl)
example : SyntaxError "import() = 1;" := rejects_sound (by rfl)
example : SyntaxError "(import.defer()) = 1;" := rejects_sound (by rfl)
example : SyntaxError "(import.source()) = 1;" := rejects_sound (by rfl)
example : SyntaxError "(await 1) = 2;" := rejects_sound (by rfl)
example : SyntaxError "for (await using item of []) { var item; }" := rejects_sound (by rfl)
example : SyntaxError "while(false){break bad;}" := rejects_sound (by rfl)
example : SyntaxError "outer: { outer: 1; }" := rejects_sound (by rfl)
example : SyntaxError "this.#x;" := rejects_sound (by rfl)
example : SyntaxError "function f(){this.#x;}" := rejects_sound (by rfl)
example : SyntaxError "class C {x = this.#z;}" := rejects_sound (by rfl)
example : check "export {unbound}; ???" = none := by rfl
example : check "export {x}; foo(); var x;" = none := by rfl
example : check "export {x}; let x = new A();" = none := by rfl
example : check "function f(){ return (async () => await 1)(); }" = none := by rfl
example : check "/* unterminated export {x};" = none := by rfl
example : check "export {a}; const a = 1; /* incomplete" = none := by rfl
example : check "export {x}; function x" = none := by rfl
example : check "import(\"m\");" = none := by rfl
example : check "export {x}; const x = \"\\uZZZZ\";" = none := by rfl
example : check "export default (() => {});" = none := by rfl
example : check "export {x}; (x);" = none := by rfl
example : ¬ SyntaxError "await 1;" :=
  JsProof.Test262.Negative.ModuleErrors.control
    (claim := .syntaxSite (.keyword ⟨"await",false⟩ "await")) (by rfl) (by
      intro q mem
      change q ∈ [Observation.keyword ⟨"await",false⟩ "await"] at mem
      cases mem with
      | head => exact .keyword rfl rfl
      | tail _ bad => cases bad)
end JsProof.Test262.Negative.ModuleErrors

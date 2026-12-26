import TestNegativeBindings
set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace JsProof.Test262.Negative.Bindings
example : rejects false "for (let let in {}) {}" = true := by rfl
example : rejects false "for (let let of []) {}" = true := by rfl
example : rejects false "let let = 1;" = true := by rfl
example : rejects false "for (var let in {}) {}" = false := by rfl
example : rejects false "for (let in {}) {}" = false := by rfl
example : rejects false "var let = 1;" = false := by rfl
#print axioms JsProof.Test262.Negative.Bindings.check
#print axioms JsProof.Test262.Negative.Bindings.rest_iff
#print axioms JsProof.Test262.Negative.Bindings.distinct_iff
#print axioms JsProof.Test262.Negative.Bindings.Isolated.exact_suffix
#print axioms JsProof.Test262.Negative.Bindings.explains
#print axioms JsProof.Test262.Negative.Bindings.sound
#print axioms JsProof.Test262.Negative.Bindings.rejects_sound
#print axioms JsProof.Test262.Negative.Bindings.both
#print axioms JsProof.Test262.Negative.Bindings.rejects_both
#print axioms JsProof.Test262.Negative.Bindings.SyntaxError.excludes
example : check false "class C { m([...a] = []){} }" = none := by rfl
example : check true "class C { m([...a] = []){} }" = none := by rfl
example : check false "class C { m([...[x]]){} }" = none := by rfl
example : check true "class C { m([...[x]]){} }" = none := by rfl
example : check false "class C { m([...{x}]){} }" = none := by rfl
example : check true "class C { m([...{x}]){} }" = none := by rfl
example : check false "class C { async *g(...[x,y]){} }" = none := by rfl
example : check true "class C { async *g(...[x,y]){} }" = none := by rfl
example : check false "class C { async *g(...{x}){} }" = none := by rfl
example : check true "class C { async *g(...{x}){} }" = none := by rfl
example : check false "class C { set value(x = 0){} get value(){return 0} }" = none := by rfl
example : check true "class C { set value(x = 0){} get value(){return 0} }" = none := by rfl
example : check false "class C { m([x]) { 0; \"use strict\"; } }" = none := by rfl
example : check true "class C { m([x]) { 0; \"use strict\"; } }" = none := by rfl
example : check false "class C { m(a = 0) { \"use strict\" + x; } }" = none := by rfl
example : check true "class C { m(a = 0) { \"use strict\" + x; } }" = none := by rfl
example : check false "class C { m(x) { \"use strict\" } }" = none := by rfl
example : check true "class C { m(x) { \"use strict\" } }" = none := by rfl
example : check false "class C { m(x, {x:y}){} }" = none := by rfl
example : check true "class C { m(x, {x:y}){} }" = none := by rfl
example : check false "class C { constructor(x, {x:y}){} }" = none := by rfl
example : check true "class C { constructor(x, {x:y}){} }" = none := by rfl
example : check false "class C extends B { constructor() { super(); } }" = none := by rfl
example : check true "class C extends B { constructor() { super(); } }" = none := by rfl
example : check false "class C { async() { var await; } }" = none := by rfl
example : check true "class C { async() { var await; } }" = none := by rfl
example : check false "class C { async\nf(){ var await; } }" = none := by rfl
example : check true "class C { async\nf(){ var await; } }" = none := by rfl
example : check false "class C { async/*\n*/*g(){ var await; } }" = none := by rfl
example : check true "class C { async/*\n*/*g(){ var await; } }" = none := by rfl
example : check false "class C { #x(){} }" = none := by rfl
example : check true "class C { #x(){} }" = none := by rfl
example : check false "class C { static() { var await; } }" = none := by rfl
example : check true "class C { static() { var await; } }" = none := by rfl
example : check false "class await { }" = none := by rfl
example : check true "class await { }" = none := by rfl
example : check false "class C { get(x){} set(x,y){} }" = none := by rfl
example : check true "class C { get(x){} set(x,y){} }" = none := by rfl
example : check false "async\nfunction f(){var await;}" = none := by rfl
example : check true "async\nfunction f(){var await;}" = none := by rfl
example : check false "function f(a, [b]){}" = none := by rfl
example : check true "function f(a, [b]){}" = none := by rfl
example : check false "function f(...[a,b]){}" = none := by rfl
example : check true "function f(...[a,b]){}" = none := by rfl
example : check false "function f({...x}){}" = none := by rfl
example : check true "function f({...x}){}" = none := by rfl
example : check false "function f(a=0) { (\"use strict\"); }" = none := by rfl
example : check true "function f(a=0) { (\"use strict\"); }" = none := by rfl
example : check false "function f(a=0) { \"use\\x20strict\"; }" = none := by rfl
example : check true "function f(a=0) { \"use\\x20strict\"; }" = none := by rfl
example : check false "function f(x=0) { \"use strict\"\n+0; }" = none := by rfl
example : check true "function f(x=0) { \"use strict\"\n+0; }" = none := by rfl
example : check false "function f(a=0){ \"use strict\"\n[\"length\"]; }" = none := by rfl
example : check true "function f(a=0){ \"use strict\"\n[\"length\"]; }" = none := by rfl
example : check false "function f([x]) { var x; }" = none := by rfl
example : check true "function f([x]) { var x; }" = none := by rfl
example : check false "function f(a = 0){ var a; }" = none := by rfl
example : check true "function f(a = 0){ var a; }" = none := by rfl
example : check false "function f(a = 0){ 0; \"use strict\"; }" = none := by rfl
example : check true "function f(a = 0){ 0; \"use strict\"; }" = none := by rfl
example : check false "function f([...x] = []){}" = none := by rfl
example : check true "function f([...x] = []){}" = none := by rfl
example : check false "0, ([...x, y]);" = none := by rfl
example : check true "0, ([...x, y]);" = none := by rfl
example : check false "async([...x, y]);" = none := by rfl
example : check true "async([...x, y]);" = none := by rfl
example : check false "var o = {...x, y};" = none := by rfl
example : check true "var o = {...x, y};" = none := by rfl
example : check false "var o = [...x = []];" = none := by rfl
example : check true "var o = [...x = []];" = none := by rfl
example : check false "var o = ([...x,y]);" = none := by rfl
example : check true "var o = ([...x,y]);" = none := by rfl
example : check false "var a = [...x,y];" = none := by rfl
example : check true "var a = [...x,y];" = none := by rfl
example : check false "for (let [...x] of xs) {}" = none := by rfl
example : check true "for (let [...x] of xs) {}" = none := by rfl
example : check false "try {} catch ([...x]) {}" = none := by rfl
example : check true "try {} catch ([...x]) {}" = none := by rfl
example : check false "// language class C { m(x){} }" = none := by rfl
example : check true "// language class C { m(x){} }" = none := by rfl
example : check false "/* function g(...x,){} */ class C { #foo(){} }" = none := by rfl
example : check true "/* function g(...x,){} */ class C { #foo(){} }" = none := by rfl
example : check false "function f(a,a) {}" = none := by rfl
example : SyntaxError true "function f(a,a) {}" := rejects_sound (by rfl)
example : check false "(function f(a,\\u0061){})" = none := by rfl
example : SyntaxError true "(function f(a,\\u0061){})" := rejects_sound (by rfl)
example : check false "function *g(x,x) {}" = none := by rfl
example : SyntaxError true "function *g(x,x) {}" := rejects_sound (by rfl)
example : check false "function f(eval){}" = none := by rfl
example : SyntaxError true "function f(eval){}" := rejects_sound (by rfl)
example : check false "function f(yield){}" = none := by rfl
example : SyntaxError true "function f(yield){}" := rejects_sound (by rfl)
example : check false "function f(x = yield){}" = none := by rfl
example : SyntaxError true "function f(x = yield){}" := rejects_sound (by rfl)
example : check false "try{} catch(arguments){}" = none := by rfl
example : SyntaxError true "try{} catch(arguments){}" := rejects_sound (by rfl)
example : check false "var [eval] = [];" = none := by rfl
example : SyntaxError true "var [eval] = [];" := rejects_sound (by rfl)
example : SyntaxError false "class C { f(...x,){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { f(...x,){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { f(...x=[]){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { f(...x=[]){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { f([...[x]=[]]){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { f([...[x]=[]]){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { f([...{x}, y]){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { f([...{x}, y]){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #f([...x,]){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #f([...x,]){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static async *#f([...[x],y]=[]){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static async *#f([...[x],y]=[]){} }" := rejects_sound (by rfl)
example : SyntaxError false "0, class { m({...{x}}){} };" := rejects_sound (by rfl)
example : SyntaxError true "0, class { m({...{x}}){} };" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(x, {k:x}){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(x, {k:x}){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(...[x, \\u{78}]){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(...[x, \\u{78}]){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(x, \\u0078){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(x, \\u0078){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(...a) { \"use strict\" } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(...a) { \"use strict\" } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m([x]) { \"use strict\"; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m([x]) { \"use strict\"; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m({...x}) { 'use strict'; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m({...x}) { 'use strict'; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { get a(x){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { get a(x){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { set a(...x){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { set a(...x){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { set a(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { set a(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { set a(x,y){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { set a(x,y){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { # x(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { # x(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #/**/x(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #/**/x(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { f() { super(); } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { f() { super(); } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { constructor() { super(); } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { constructor() { super(); } }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends B { static constructor() { super(); } }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends B { static constructor() { super(); } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { f(x = yield){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { f(x = yield){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { async *g() { var aw\\u0061it; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { async *g() { var aw\\u0061it; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { async f() { void await; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { async f() { void await; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { async f() { await: ; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { async f() { await: ; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { *g() { yield: ; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { *g() { yield: ; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static { var await; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static { var await; } }" := rejects_sound (by rfl)
example : SyntaxError false "class y\\u0069eld {}" := rejects_sound (by rfl)
example : SyntaxError true "class y\\u0069eld {}" := rejects_sound (by rfl)
example : SyntaxError false "var C = class let {};" := rejects_sound (by rfl)
example : SyntaxError true "var C = class let {};" := rejects_sound (by rfl)
example : SyntaxError false "function f(...[x, x]){}" := rejects_sound (by rfl)
example : SyntaxError true "function f(...[x, x]){}" := rejects_sound (by rfl)
example : SyntaxError false "function f(x, x = 0){}" := rejects_sound (by rfl)
example : SyntaxError true "function f(x, x = 0){}" := rejects_sound (by rfl)
example : SyntaxError false "function f(a,a){\"use strict\";}" := rejects_sound (by rfl)
example : SyntaxError true "function f(a,a){\"use strict\";}" := rejects_sound (by rfl)
example : SyntaxError false "var f = function* ([...x,y]){};" := rejects_sound (by rfl)
example : SyntaxError true "var f = function* ([...x,y]){};" := rejects_sound (by rfl)
example : SyntaxError false "0, ({ f({x}){\"use strict\";} });" := rejects_sound (by rfl)
example : SyntaxError true "0, ({ f({x}){\"use strict\";} });" := rejects_sound (by rfl)
example : SyntaxError false "(async (...a,)=>{});" := rejects_sound (by rfl)
example : SyntaxError true "(async (...a,)=>{});" := rejects_sound (by rfl)
example : SyntaxError false "var f = ([...x,y])=>{};" := rejects_sound (by rfl)
example : SyntaxError true "var f = ([...x,y])=>{};" := rejects_sound (by rfl)
example : SyntaxError false "0, (x,x)=>{};" := rejects_sound (by rfl)
example : SyntaxError true "0, (x,x)=>{};" := rejects_sound (by rfl)
example : SyntaxError false "function f([x]){\"use strict\";}" := rejects_sound (by rfl)
example : SyntaxError true "function f([x]){\"use strict\";}" := rejects_sound (by rfl)
example : SyntaxError false "function f({...x=0}){}" := rejects_sound (by rfl)
example : SyntaxError true "function f({...x=0}){}" := rejects_sound (by rfl)
example : SyntaxError false "const [...x=0] = [];" := rejects_sound (by rfl)
example : SyntaxError true "const [...x=0] = [];" := rejects_sound (by rfl)
example : SyntaxError false "let {...x,} = {};" := rejects_sound (by rfl)
example : SyntaxError true "let {...x,} = {};" := rejects_sound (by rfl)
example : SyntaxError false "try{} catch ([...[x],y]) {}" := rejects_sound (by rfl)
example : SyntaxError true "try{} catch ([...[x],y]) {}" := rejects_sound (by rfl)
example : SyntaxError false "for (const [...a, b] of xs){}" := rejects_sound (by rfl)
example : SyntaxError true "for (const [...a, b] of xs){}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){ for await (let [...x,y] of xs){} }" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){ for await (let [...x,y] of xs){} }" := rejects_sound (by rfl)
example : check false "class C { f(...x" = none := by rfl
example : check false "class C { f(...x,)" = none := by rfl
example : check false "/* unterminated function f([x]) {\"use strict\";}" = none := by rfl
example : check false "var a = /function f([x]) {\"use strict\";}/" = none := by rfl
example : check false "function f([...x, y]);" = none := by rfl
example : check false "0, ([...x, y]) => x;" = none := by rfl
example : check false "f([...x, y]);" = none := by rfl
example : check false "class C { async/*comment*/m() { var await; } }" = none := by rfl
example : check false "function f(a = x + y) { \"use strict\"; }" = none := by rfl
example : check false "class C { f(x,x)" = none := by rfl
example : ¬ SyntaxError false "function f(){}" := by
  apply JsProof.Test262.Negative.Bindings.control
    (claim := ⟨[.params false .function false []], []⟩) (by rfl)
  intro q mem
  cases mem with
  | head => exact .params ⟨.fn, fun _ => .empty, fun _ => .nil⟩
  | tail _ impossible => cases impossible
#print axioms JsProof.Test262.Negative.Bindings.control
end JsProof.Test262.Negative.Bindings

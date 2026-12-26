import TestNegativeIterations
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.Negative.IterationErrors
#print axioms JsProof.Test262.Negative.IterationErrors.assignable_iff
#print axioms JsProof.Test262.Negative.IterationErrors.Head.checked
#print axioms JsProof.Test262.Negative.IterationErrors.Head.initializer
#print axioms JsProof.Test262.Negative.IterationErrors.Head.single
#print axioms JsProof.Test262.Negative.IterationErrors.Allowed.checked
#print axioms JsProof.Test262.Negative.IterationErrors.Allowed.sloppy
#print axioms JsProof.Test262.Negative.IterationErrors.unread
#print axioms JsProof.Test262.Negative.IterationErrors.Isolated.exact_suffix
#print axioms JsProof.Test262.Negative.IterationErrors.failure
#print axioms JsProof.Test262.Negative.IterationErrors.check
#print axioms JsProof.Test262.Negative.IterationErrors.explains
#print axioms JsProof.Test262.Negative.IterationErrors.sound
#print axioms JsProof.Test262.Negative.IterationErrors.rejects_sound
#print axioms JsProof.Test262.Negative.IterationErrors.rejects_both
#print axioms JsProof.Test262.Negative.IterationErrors.SyntaxError.excludes
example : check false "var a, b = 42, c;" = none := by rfl
example : check true "var a, b = 42, c;" = none := by rfl
example : check false "function f() { var a = 0,b = 1,c; }" = none := by rfl
example : check true "function f() { var a = 0,b = 1,c; }" = none := by rfl
example : check false "for (var x in o) {}" = none := by rfl
example : check true "for (var x in o) {}" = none := by rfl
example : check false "for (var x of a) {var x;}" = none := by rfl
example : check true "for (var x of a) {var x;}" = none := by rfl
example : check false "for (let x of []) {let x;}" = none := by rfl
example : check true "for (let x of []) {let x;}" = none := by rfl
example : check false "for (const [x,y] in o) {var z;}" = none := by rfl
example : check true "for (const [x,y] in o) {var z;}" = none := by rfl
example : check false "for (const {x:y} of []) {var x;}" = none := by rfl
example : check true "for (const {x:y} of []) {var x;}" = none := by rfl
example : check false "for (var [x,x] of []){}" = none := by rfl
example : check true "for (var [x,x] of []){}" = none := by rfl
example : check false "for ([x,x] of []){}" = none := by rfl
example : check true "for ([x,x] of []){}" = none := by rfl
example : check false "for ({x:y} in z){}" = none := by rfl
example : check true "for ({x:y} in z){}" = none := by rfl
example : check false "for (let x; false; ) { var y; }" = none := by rfl
example : check true "for (let x; false; ) { var y; }" = none := by rfl
example : check false "for (let x=0; false; ) {var z;}" = none := by rfl
example : check true "for (let x=0; false; ) {var z;}" = none := by rfl
example : check false "for (var x in [],[]) {}" = none := by rfl
example : check true "for (var x in [],[]) {}" = none := by rfl
example : check false "for(x in [], []) {}" = none := by rfl
example : check true "for(x in [], []) {}" = none := by rfl
example : check false "for (x of (a,b)) {}" = none := by rfl
example : check true "for (x of (a,b)) {}" = none := by rfl
example : check false "for (using of []) {}" = none := by rfl
example : check true "for (using of []) {}" = none := by rfl
example : check false "for (using of of[x]) {}" = none := by rfl
example : check true "for (using of of[x]) {}" = none := by rfl
example : check false "for(let of of []){}" = none := by rfl
example : check true "for(let of of []){}" = none := by rfl
example : check false "for (\\u0061sync of [1]) {}" = none := by rfl
example : check true "for (\\u0061sync of [1]) {}" = none := by rfl
example : check false "for (using x of []) {let x;}" = none := by rfl
example : check true "for (using x of []) {let x;}" = none := by rfl
example : check false "async function f(){ for await (async of []){} }" = none := by rfl
example : check true "async function f(){ for await (async of []){} }" = none := by rfl
example : check false "async function f(){ for await (await using x of []){} }" = none := by rfl
example : check true "async function f(){ for await (await using x of []){} }" = none := by rfl
example : check false "async function f(){for await (const [...[x]] of [[]]){}}" = none := by rfl
example : check true "async function f(){for await (const [...[x]] of [[]]){}}" = none := by rfl
example : check false "async function* f(){for await (let [...{x}] of [[]]){}}" = none := by rfl
example : check true "async function* f(){for await (let [...{x}] of [[]]){}}" = none := by rfl
example : check false "function* f(){ for([x=yield] of []){} }" = none := by rfl
example : check true "function* f(){ for([x=yield] of []){} }" = none := by rfl
example : check false "function* f(){ for([x[yield]] of []){} }" = none := by rfl
example : check true "function* f(){ for([x[yield]] of []){} }" = none := by rfl
example : check false "for ([x[arguments]] in o) {}" = none := by rfl
example : check true "for ([x[arguments]] in o) {}" = none := by rfl
example : check false "for ([x[eval]] of []){}" = none := by rfl
example : check true "for ([x[eval]] of []){}" = none := by rfl
example : check false "for ({eval:x} of []){}" = none := by rfl
example : check true "for ({eval:x} of []){}" = none := by rfl
example : check false "for ([x = eval] of []){}" = none := by rfl
example : check true "for ([x = eval] of []){}" = none := by rfl
example : check false "for ([x = arguments] of []){}" = none := by rfl
example : check true "for ([x = arguments] of []){}" = none := by rfl
example : check false "for ([this.x] in o){}" = none := by rfl
example : check true "for ([this.x] in o){}" = none := by rfl
example : check false "for ([...x] of []){}" = none := by rfl
example : check true "for ([...x] of []){}" = none := by rfl
example : check false "for ([...[x]] of []){}" = none := by rfl
example : check true "for ([...[x]] of []){}" = none := by rfl
example : check false "for ({...x} of []){}" = none := by rfl
example : check true "for ({...x} of []){}" = none := by rfl
example : check false "0, [x] = [];" = none := by rfl
example : check true "0, [x] = [];" = none := by rfl
example : check false "0, {x:y} = {};" = none := by rfl
example : check true "0, {x:y} = {};" = none := by rfl
example : check false "0, [{x:y}] = [];" = none := by rfl
example : check true "0, [{x:y}] = [];" = none := by rfl
example : check false "0, [x?.y];" = none := by rfl
example : check true "0, [x?.y];" = none := by rfl
example : check false "0, [{m(){}}.x] = [];" = none := by rfl
example : check true "0, [{m(){}}.x] = [];" = none := by rfl
example : check false "0, [{get x(){}}.y] = [];" = none := by rfl
example : check true "0, [{get x(){}}.y] = [];" = none := by rfl
example : check false "try{}catch([x,y]){let z;}" = none := by rfl
example : check true "try{}catch([x,y]){let z;}" = none := by rfl
example : check false "try{}catch(x){var x;}" = none := by rfl
example : check true "try{}catch(x){var x;}" = none := by rfl
example : check false "try{}catch(e){function f(){}}" = none := by rfl
example : check true "try{}catch(e){function f(){}}" = none := by rfl
example : check false "f().x = 1;" = none := by rfl
example : check true "f().x = 1;" = none := by rfl
example : check false "f()[0] += 1;" = none := by rfl
example : check true "f()[0] += 1;" = none := by rfl
example : check false "f()\n++x;" = none := by rfl
example : check true "f()\n++x;" = none := by rfl
example : check false "f()/*\n*/++x;" = none := by rfl
example : check true "f()/*\n*/++x;" = none := by rfl
example : check false "++f().x;" = none := by rfl
example : check true "++f().x;" = none := by rfl
example : check false "(f()).x += 1;" = none := by rfl
example : check true "(f()).x += 1;" = none := by rfl
example : check false "const f = () => 0;" = none := by rfl
example : check true "const f = () => 0;" = none := by rfl
example : check false "for (f().x of []){}" = none := by rfl
example : check true "for (f().x of []){}" = none := by rfl
example : check false "if(true){}" = none := by rfl
example : check true "if(true){}" = none := by rfl
example : check false "/* for (let x=1 of []) {} */ 0;" = none := by rfl
example : check true "/* for (let x=1 of []) {} */ 0;" = none := by rfl
example : check false "if(false){let\n[x]=[];}" = none := by rfl
example : check true "if(false){let\n[x]=[];}" = none := by rfl
example : check false "if(false){const [a]=[];}" = none := by rfl
example : check true "if(false){const [a]=[];}" = none := by rfl
example : check false "var a, arguments = 42;" = none := by rfl
example : SyntaxError true "var a, arguments = 42;" := rejects_sound (by rfl)
example : check false "var eval = 1, b;" = none := by rfl
example : SyntaxError true "var eval = 1, b;" := rejects_sound (by rfl)
example : check false "var a = 0, arguments, b;" = none := by rfl
example : SyntaxError true "var a = 0, arguments, b;" := rejects_sound (by rfl)
example : check false "function f(){ var eval, eval; }" = none := by rfl
example : SyntaxError true "function f(){ var eval, eval; }" := rejects_sound (by rfl)
example : check false "for (var x = 1 in o) {}" = none := by rfl
example : SyntaxError true "for (var x = 1 in o) {}" := rejects_sound (by rfl)
example : check false "for ([arguments] of []){}" = none := by rfl
example : SyntaxError true "for ([arguments] of []){}" := rejects_sound (by rfl)
example : check false "for ({eval} in {}){}" = none := by rfl
example : SyntaxError true "for ({eval} in {}){}" := rejects_sound (by rfl)
example : check false "for ({eval=0} of []){}" = none := by rfl
example : SyntaxError true "for ({eval=0} of []){}" := rejects_sound (by rfl)
example : check false "for ([x[yield]] in o){}" = none := by rfl
example : SyntaxError true "for ([x[yield]] in o){}" := rejects_sound (by rfl)
example : check false "for ([x=yield] in o){}" = none := by rfl
example : SyntaxError true "for ([x=yield] in o){}" := rejects_sound (by rfl)
example : check false "for ({x: {x=yield}} of []){}" = none := by rfl
example : SyntaxError true "for ({x: {x=yield}} of []){}" := rejects_sound (by rfl)
example : check false "0, [x = yield] = [];" = none := by rfl
example : SyntaxError true "0, [x = yield] = [];" := rejects_sound (by rfl)
example : check false "0, [arguments] = [];" = none := by rfl
example : SyntaxError true "0, [arguments] = [];" := rejects_sound (by rfl)
example : check false "0, { eval } = {};" = none := by rfl
example : SyntaxError true "0, { eval } = {};" := rejects_sound (by rfl)
example : check false "0, {x:x[yield]} = {};" = none := by rfl
example : SyntaxError true "0, {x:x[yield]} = {};" := rejects_sound (by rfl)
example : SyntaxError false "for (let x = 0 in obj) {}" := rejects_sound (by rfl)
example : SyntaxError true "for (let x = 0 in obj) {}" := rejects_sound (by rfl)
example : SyntaxError false "for (var [x] = 0 in obj) {}" := rejects_sound (by rfl)
example : SyntaxError true "for (var [x] = 0 in obj) {}" := rejects_sound (by rfl)
example : SyntaxError false "for (const x=1 of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (const x=1 of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (let x,y in obj) {}" := rejects_sound (by rfl)
example : SyntaxError true "for (let x,y in obj) {}" := rejects_sound (by rfl)
example : SyntaxError false "for (let x=0, y=1 in obj) {}" := rejects_sound (by rfl)
example : SyntaxError true "for (let x=0, y=1 in obj) {}" := rejects_sound (by rfl)
example : SyntaxError false "for (let x, y of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (let x, y of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (let [x,x] in obj) {}" := rejects_sound (by rfl)
example : SyntaxError true "for (let [x,x] in obj) {}" := rejects_sound (by rfl)
example : SyntaxError false "for (const [x,x] of []) {}" := rejects_sound (by rfl)
example : SyntaxError true "for (const [x,x] of []) {}" := rejects_sound (by rfl)
example : SyntaxError false "for (var {x} = 1 of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (var {x} = 1 of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (var [x] = 1 of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (var [x] = 1 of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (var x=0 of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (var x=0 of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (let let in {}){}" := rejects_sound (by rfl)
example : SyntaxError true "for (let let in {}){}" := rejects_sound (by rfl)
example : SyntaxError false "for (let x of []) {var x;}" := rejects_sound (by rfl)
example : SyntaxError true "for (let x of []) {var x;}" := rejects_sound (by rfl)
example : SyntaxError false "for (let [x,y] in obj){var y;}" := rejects_sound (by rfl)
example : SyntaxError true "for (let [x,y] in obj){var y;}" := rejects_sound (by rfl)
example : SyntaxError false "for (const {x:y} of []){var y;}" := rejects_sound (by rfl)
example : SyntaxError true "for (const {x:y} of []){var y;}" := rejects_sound (by rfl)
example : SyntaxError false "for (using x of []){var x;}" := rejects_sound (by rfl)
example : SyntaxError true "for (using x of []){var x;}" := rejects_sound (by rfl)
example : SyntaxError false "for (using x in o){}" := rejects_sound (by rfl)
example : SyntaxError true "for (using x in o){}" := rejects_sound (by rfl)
example : SyntaxError false "for (using let of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (using let of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (let x=1;false;) {var x;}" := rejects_sound (by rfl)
example : SyntaxError true "for (let x=1;false;) {var x;}" := rejects_sound (by rfl)
example : SyntaxError false "for (let x; false;) {var x;}" := rejects_sound (by rfl)
example : SyntaxError true "for (let x; false;) {var x;}" := rejects_sound (by rfl)
example : SyntaxError false "for (let of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (let of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (async of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (async of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (var x o\\u0066 []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (var x o\\u0066 []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (x of [], []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (x of [], []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (var x of [], []){}" := rejects_sound (by rfl)
example : SyntaxError true "for (var x of [], []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ((this) of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ((this) of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (this in {}){}" := rejects_sound (by rfl)
example : SyntaxError true "for (this in {}){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([[(x,y)]] of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([[(x,y)]] of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ({ m(){} } in o){}" := rejects_sound (by rfl)
example : SyntaxError true "for ({ m(){} } in o){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([{ get x(){} }] of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([{ get x(){} }] of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([x?.y = 42] of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([x?.y = 42] of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([...x, y] in obj){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([...x, y] in obj){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([...x,] of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([...x,] of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([...x, ...y] of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([...x, ...y] of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([...x = 1] of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([...x = 1] of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ([...[ (x,y) ]] of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ([...[ (x,y) ]] of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ({...x, y} of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ({...x, y} of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ({...x,} of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ({...x,} of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for ({...{x}} of []){}" := rejects_sound (by rfl)
example : SyntaxError true "for ({...{x}} of []){}" := rejects_sound (by rfl)
example : SyntaxError false "for (var x of []) let [a]=0;" := rejects_sound (by rfl)
example : SyntaxError true "for (var x of []) let [a]=0;" := rejects_sound (by rfl)
example : SyntaxError false "for (;false;) let [a]=0;" := rejects_sound (by rfl)
example : SyntaxError true "for (;false;) let [a]=0;" := rejects_sound (by rfl)
example : SyntaxError false "var a; for (a of [], []) {}" := rejects_sound (by rfl)
example : SyntaxError true "var a; for (a of [], []) {}" := rejects_sound (by rfl)
example : SyntaxError false "0, [{ get f(){} }] = [];" := rejects_sound (by rfl)
example : SyntaxError true "0, [{ get f(){} }] = [];" := rejects_sound (by rfl)
example : SyntaxError false "0, [x?.y=0] = [];" := rejects_sound (by rfl)
example : SyntaxError true "0, [x?.y=0] = [];" := rejects_sound (by rfl)
example : SyntaxError false "0, {a:b?.c=0} = {};" := rejects_sound (by rfl)
example : SyntaxError true "0, {a:b?.c=0} = {};" := rejects_sound (by rfl)
example : SyntaxError false "0, [{set x(v){throw new Error(\"bad\");}}?.x=1]=[];" := rejects_sound (by rfl)
example : SyntaxError true "0, [{set x(v){throw new Error(\"bad\");}}?.x=1]=[];" := rejects_sound (by rfl)
example : SyntaxError false "0, [...x, y] = [];" := rejects_sound (by rfl)
example : SyntaxError true "0, [...x, y] = [];" := rejects_sound (by rfl)
example : SyntaxError false "0, [[(x,y)]] = [];" := rejects_sound (by rfl)
example : SyntaxError true "0, [[(x,y)]] = [];" := rejects_sound (by rfl)
example : SyntaxError false "0, {...x,} = {};" := rejects_sound (by rfl)
example : SyntaxError true "0, {...x,} = {};" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){for await(let [x]=1 of []){}}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){for await(let [x]=1 of []){}}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){for await(const [...x, y] of []){}}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){for await(const [...x, y] of []){}}" := rejects_sound (by rfl)
example : SyntaxError false "async function* f(){for await(var [...{x}=[]] of []){}}" := rejects_sound (by rfl)
example : SyntaxError true "async function* f(){for await(var [...{x}=[]] of []){}}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){for await (await using x = obj of []) {}}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){for await (await using x = obj of []) {}}" := rejects_sound (by rfl)
example : SyntaxError false "function* g(){for({yield} of []){}}" := rejects_sound (by rfl)
example : SyntaxError true "function* g(){for({yield} of []){}}" := rejects_sound (by rfl)
example : SyntaxError false "function* g(){0,{yield}={};}" := rejects_sound (by rfl)
example : SyntaxError true "function* g(){0,{yield}={};}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){ \"use strict\"; var a, eval; }" := rejects_sound (by rfl)
example : SyntaxError true "function f(){ \"use strict\"; var a, eval; }" := rejects_sound (by rfl)
example : SyntaxError false "try{}catch([x,x]){}" := rejects_sound (by rfl)
example : SyntaxError true "try{}catch([x,x]){}" := rejects_sound (by rfl)
example : SyntaxError false "try{}catch(e){let e;}" := rejects_sound (by rfl)
example : SyntaxError true "try{}catch(e){let e;}" := rejects_sound (by rfl)
example : SyntaxError false "try{}catch(e){function e(){}}" := rejects_sound (by rfl)
example : SyntaxError true "try{}catch(e){function e(){}}" := rejects_sound (by rfl)
example : SyntaxError false "for (async of [1]){}" := rejects_sound (by rfl)
example : SyntaxError true "for (async of [1]){}" := rejects_sound (by rfl)
example : SyntaxError false "for(x in {value;}){}" := rejects_sound (by rfl)
example : SyntaxError true "for(x in {value;}){}" := rejects_sound (by rfl)
example : SyntaxError false "var a; for(a = 0 in {}){}" := rejects_sound (by rfl)
example : SyntaxError true "var a; for(a = 0 in {}){}" := rejects_sound (by rfl)
example : SyntaxError false "for(;false;) let\n[x] = 0;" := rejects_sound (by rfl)
example : SyntaxError true "for(;false;) let\n[x] = 0;" := rejects_sound (by rfl)
example : SyntaxError false "if(false) let\n[a]=1;" := rejects_sound (by rfl)
example : SyntaxError true "if(false) let\n[a]=1;" := rejects_sound (by rfl)
example : SyntaxError false "if(false){L: let\n[a]=1;}" := rejects_sound (by rfl)
example : SyntaxError true "if(false){L: let\n[a]=1;}" := rejects_sound (by rfl)
example : SyntaxError false "do let\n[a]=0\nwhile(false);" := rejects_sound (by rfl)
example : SyntaxError true "do let\n[a]=0\nwhile(false);" := rejects_sound (by rfl)
example : SyntaxError false "while(false) let\n[a]=0;" := rejects_sound (by rfl)
example : SyntaxError true "while(false) let\n[a]=0;" := rejects_sound (by rfl)
example : SyntaxError false "for (var x of []) let\n[a] = 1;" := rejects_sound (by rfl)
example : SyntaxError true "for (var x of []) let\n[a] = 1;" := rejects_sound (by rfl)
example : check false "for (let x = 0" = none := by rfl
example : check false "for(let x,y" = none := by rfl
example : check false "0, [x?.y]" = none := by rfl
example : check false "0, [x,] == []" = none := by rfl
example : check false "for(f()" = none := by rfl
example : check false "var x, eval" = none := by rfl
example : check false "var x, arguments = 1" = none := by rfl
example : check false "for (var x == 0 of []){}" = none := by rfl
example : check false "f()" = none := by rfl
example : check false "++f()" = none := by rfl
example : check false "for (let x of []) {f();var x;}" = none := by rfl
example : check false "try{}catch([x,x]" = none := by rfl
example : check false "0, [{ set y(v) {throw new Error(\"bad)}}?.x=1] = [];" = none := by rfl
example : check false "if (false) let\nx;" = none := by rfl
example : ¬ SyntaxError false "f() = 0;" := by
  refine control (claim := ⟨[.target .call], []⟩) (by rfl) ?_
  intro q mem
  cases mem with
  | head => exact .target .legacy
  | tail _ m => cases m
#print axioms JsProof.Test262.Negative.IterationErrors.control
example : check true "for (f() of []) {}" = some (.target .call) := by rfl
example : check true "f() += 1;" = some (.target .call) := by rfl
example : check false "for (\\u0075sing x of []) {}" = some (.separator ⟨"using", true⟩ "using") := by rfl
end JsProof.Test262.Negative.IterationErrors

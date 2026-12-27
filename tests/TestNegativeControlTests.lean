import TestNegativeControl
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.Negative.ControlErrors
#print axioms JsProof.Test262.Negative.ControlErrors.reaches_iff
#print axioms JsProof.Test262.Negative.ControlErrors.static_boundary
#print axioms JsProof.Test262.Negative.ControlErrors.function_boundary
#print axioms JsProof.Test262.Negative.ControlErrors.named_block
#print axioms JsProof.Test262.Negative.ControlErrors.Fits.checked
#print axioms JsProof.Test262.Negative.ControlErrors.Allowed.checked
#print axioms JsProof.Test262.Negative.ControlErrors.Allowed.sloppy
#print axioms JsProof.Test262.Negative.ControlErrors.scan_sound
#print axioms JsProof.Test262.Negative.ControlErrors.Isolated.scanned
#print axioms JsProof.Test262.Negative.ControlErrors.failure
#print axioms JsProof.Test262.Negative.ControlErrors.check
#print axioms JsProof.Test262.Negative.ControlErrors.explains
#print axioms JsProof.Test262.Negative.ControlErrors.sound
#print axioms JsProof.Test262.Negative.ControlErrors.rejects_sound
#print axioms JsProof.Test262.Negative.ControlErrors.rejects_both
#print axioms JsProof.Test262.Negative.ControlErrors.SyntaxError.excludes
example : check false "outer: while (true) { if (false) break outer; }" = none := by rfl
example : check true "outer: while (true) { if (false) break outer; }" = none := by rfl
example : check false "outer: while (true) { if (false) continue \\u006Futer; }" = none := by rfl
example : check true "outer: while (true) { if (false) continue \\u006Futer; }" = none := by rfl
example : check false "outer: while (true) { break\nmissing; }" = none := by rfl
example : check true "outer: while (true) { break\nmissing; }" = none := by rfl
example : check false "outer: { break outer; }" = none := by rfl
example : check true "outer: { break outer; }" = none := by rfl
example : check false "while(true) { label: { continue; } }" = none := by rfl
example : check true "while(true) { label: { continue; } }" = none := by rfl
example : check false "while(true) { function f(){ return 3; } }" = none := by rfl
example : check true "while(true) { function f(){ return 3; } }" = none := by rfl
example : check false "function f(){ class C{ static { while(true){ break; } } } }" = none := by rfl
example : check true "function f(){ class C{ static { while(true){ break; } } } }" = none := by rfl
example : check false "try { throw 1; } catch(e) { 1; }" = none := by rfl
example : check true "try { throw 1; } catch(e) { 1; }" = none := by rfl
example : check false "try {} finally {}" = none := by rfl
example : check true "try {} finally {}" = none := by rfl
example : check false "try {} catch {}" = none := by rfl
example : check true "try {} catch {}" = none := by rfl
example : check false "switch(x){ case 1: break; default: break; }" = none := by rfl
example : check true "switch(x){ case 1: break; default: break; }" = none := by rfl
example : check false "do {} while (0);" = none := by rfl
example : check true "do {} while (0);" = none := by rfl
example : check false "if (x) y=1\nelse y=2;" = none := by rfl
example : check true "if (x) y=1\nelse y=2;" = none := by rfl
example : check false "if (x) y=1/*\n*/else y=2;" = none := by rfl
example : check true "if (x) y=1/*\n*/else y=2;" = none := by rfl
example : check false "for(;;) {}" = none := by rfl
example : check true "for(;;) {}" = none := by rfl
example : check false "for(let x of xs){}" = none := by rfl
example : check true "for(let x of xs){}" = none := by rfl
example : check false "for(x=1; x in y; x++) {}" = none := by rfl
example : check true "for(x=1; x in y; x++) {}" = none := by rfl
example : check false "for(let f=()=>{x++;}; ; ){}" = none := by rfl
example : check true "for(let f=()=>{x++;}; ; ){}" = none := by rfl
example : check false "for(x; ()=>{x++;}; x++){}" = none := by rfl
example : check true "for(x; ()=>{x++;}; x++){}" = none := by rfl
example : check false "debugger;" = none := by rfl
example : check true "debugger;" = none := by rfl
example : check false "this;" = none := by rfl
example : check true "this;" = none := by rfl
example : check false "true;" = none := by rfl
example : check true "true;" = none := by rfl
example : check false "class C { #x; m(){ #x in this; } }" = none := by rfl
example : check true "class C { #x; m(){ #x in this; } }" = none := by rfl
example : check false "class C{ #x; m(){ #y in {}; } #y; }" = none := by rfl
example : check true "class C{ #x; m(){ #y in {}; } #y; }" = none := by rfl
example : check false "class C{ #x; m(){ #x in {}; } }" = none := by rfl
example : check true "class C{ #x; m(){ #x in {}; } }" = none := by rfl
example : check false "import('x');" = none := by rfl
example : check true "import('x');" = none := by rfl
example : check false "function f() { new.target; }" = none := by rfl
example : check true "function f() { new.target; }" = none := by rfl
example : check false "while(x) {x+=1;}" = none := by rfl
example : check true "while(x) {x+=1;}" = none := by rfl
example : check false "var x\n+ 3;" = none := by rfl
example : check true "var x\n+ 3;" = none := by rfl
example : check false "{ 1\n2 }" = none := by rfl
example : check true "{ 1\n2 }" = none := by rfl
example : check false "with (obj) {}" = none := by rfl
example : SyntaxError true "with (obj) {}" := rejects_sound (by rfl)
example : check false "yield;" = none := by rfl
example : SyntaxError true "yield;" := rejects_sound (by rfl)
example : check false "var a = { k:1 }; for(let in a){}" = none := by rfl
example : SyntaxError true "var a = { k:1 }; for(let in a){}" := rejects_sound (by rfl)
example : SyntaxError false "break;" := rejects_sound (by rfl)
example : SyntaxError true "break;" := rejects_sound (by rfl)
example : SyntaxError false "return;" := rejects_sound (by rfl)
example : SyntaxError true "return;" := rejects_sound (by rfl)
example : SyntaxError false "continue;" := rejects_sound (by rfl)
example : SyntaxError true "continue;" := rejects_sound (by rfl)
example : SyntaxError false "block: { continue block; }" := rejects_sound (by rfl)
example : SyntaxError true "block: { continue block; }" := rejects_sound (by rfl)
example : SyntaxError false "outer: while (x) { if (true) continue missing; }" := rejects_sound (by rfl)
example : SyntaxError true "outer: while (x) { if (true) continue missing; }" := rejects_sound (by rfl)
example : SyntaxError false "outer: while (x) { if (true) break missing; }" := rejects_sound (by rfl)
example : SyntaxError true "outer: while (x) { if (true) break missing; }" := rejects_sound (by rfl)
example : SyntaxError false "outer: while (x) { class C{static {break outer;}} }" := rejects_sound (by rfl)
example : SyntaxError true "outer: while (x) { class C{static {break outer;}} }" := rejects_sound (by rfl)
example : SyntaxError false "outer: while (x) { function f(){ break outer; } }" := rejects_sound (by rfl)
example : SyntaxError true "outer: while (x) { function f(){ break outer; } }" := rejects_sound (by rfl)
example : SyntaxError false "function f(){ class C{ static { return; } } }" := rejects_sound (by rfl)
example : SyntaxError true "function f(){ class C{ static { return; } } }" := rejects_sound (by rfl)
example : SyntaxError false "outer: while (x) { done: x++; continue done; }" := rejects_sound (by rfl)
example : SyntaxError true "outer: while (x) { done: x++; continue done; }" := rejects_sound (by rfl)
example : SyntaxError false "try{ return 1; }catch(e){ return 2; }" := rejects_sound (by rfl)
example : SyntaxError true "try{ return 1; }catch(e){ return 2; }" := rejects_sound (by rfl)
example : SyntaxError false "try {};" := rejects_sound (by rfl)
example : SyntaxError true "try {};" := rejects_sound (by rfl)
example : SyntaxError false "try {} catch(){}" := rejects_sound (by rfl)
example : SyntaxError true "try {} catch(){}" := rejects_sound (by rfl)
example : SyntaxError false "try{}finally x;" := rejects_sound (by rfl)
example : SyntaxError true "try{}finally x;" := rejects_sound (by rfl)
example : SyntaxError false "switch(x){ default: break; default: break; }" := rejects_sound (by rfl)
example : SyntaxError true "switch(x){ default: break; default: break; }" := rejects_sound (by rfl)
example : SyntaxError false "do {} while();" := rejects_sound (by rfl)
example : SyntaxError true "do {} while();" := rejects_sound (by rfl)
example : SyntaxError false "do break; x;" := rejects_sound (by rfl)
example : SyntaxError true "do break; x;" := rejects_sound (by rfl)
example : SyntaxError false "for(x; y){}" := rejects_sound (by rfl)
example : SyntaxError true "for(x; y){}" := rejects_sound (by rfl)
example : SyntaxError false "for(;{x++;};){}" := rejects_sound (by rfl)
example : SyntaxError true "for(;{x++;};){}" := rejects_sound (by rfl)
example : SyntaxError false "for(x in y; ; ){}" := rejects_sound (by rfl)
example : SyntaxError true "for(x in y; ; ){}" := rejects_sound (by rfl)
example : SyntaxError false "while () {}" := rejects_sound (by rfl)
example : SyntaxError true "while () {}" := rejects_sound (by rfl)
example : SyntaxError false "while true {}" := rejects_sound (by rfl)
example : SyntaxError true "while true {}" := rejects_sound (by rfl)
example : SyntaxError false "if (x) y=1 else y=2;" := rejects_sound (by rfl)
example : SyntaxError true "if (x) y=1 else y=2;" := rejects_sound (by rfl)
example : SyntaxError false "if(x) {}; else {}" := rejects_sound (by rfl)
example : SyntaxError true "if(x) {}; else {}" := rejects_sound (by rfl)
example : SyntaxError false "var x++;" := rejects_sound (by rfl)
example : SyntaxError true "var x++;" := rejects_sound (by rfl)
example : SyntaxError false "var x += 1;" := rejects_sound (by rfl)
example : SyntaxError true "var x += 1;" := rejects_sound (by rfl)
example : SyntaxError false "var --x;" := rejects_sound (by rfl)
example : SyntaxError true "var --x;" := rejects_sound (by rfl)
example : SyntaxError false "let let;" := rejects_sound (by rfl)
example : SyntaxError true "let let;" := rejects_sound (by rfl)
example : SyntaxError false "const x;" := rejects_sound (by rfl)
example : SyntaxError true "const x;" := rejects_sound (by rfl)
example : SyntaxError false "const a=4,b;" := rejects_sound (by rfl)
example : SyntaxError true "const a=4,b;" := rejects_sound (by rfl)
example : SyntaxError false "switch(x){ default:const a; }" := rejects_sound (by rfl)
example : SyntaxError true "switch(x){ default:const a; }" := rejects_sound (by rfl)
example : SyntaxError false "(debugger);" := rejects_sound (by rfl)
example : SyntaxError true "(debugger);" := rejects_sound (by rfl)
example : SyntaxError false "{1 2}" := rejects_sound (by rfl)
example : SyntaxError true "{1 2}" := rejects_sound (by rfl)
example : SyntaxError false "x\n++;" := rejects_sound (by rfl)
example : SyntaxError true "x\n++;" := rejects_sound (by rfl)
example : SyntaxError false "x={a;};" := rejects_sound (by rfl)
example : SyntaxError true "x={a;};" := rejects_sound (by rfl)
example : SyntaxError false "a.#x;" := rejects_sound (by rfl)
example : SyntaxError true "a.#x;" := rejects_sound (by rfl)
example : SyntaxError false "#x in obj;" := rejects_sound (by rfl)
example : SyntaxError true "#x in obj;" := rejects_sound (by rfl)
example : SyntaxError false "class C{#x; m(){ #y in {}; }}" := rejects_sound (by rfl)
example : SyntaxError true "class C{#x; m(){ #y in {}; }}" := rejects_sound (by rfl)
example : SyntaxError false "class C{static {await;}}" := rejects_sound (by rfl)
example : SyntaxError true "class C{static {await;}}" := rejects_sound (by rfl)
example : SyntaxError false "class C{static {let await;}}" := rejects_sound (by rfl)
example : SyntaxError true "class C{static {let await;}}" := rejects_sound (by rfl)
example : SyntaxError false "new.target;" := rejects_sound (by rfl)
example : SyntaxError true "new.target;" := rejects_sound (by rfl)
example : SyntaxError false "()=>{new.target;};" := rejects_sound (by rfl)
example : SyntaxError true "()=>{new.target;};" := rejects_sound (by rfl)
example : SyntaxError false "super.x;" := rejects_sound (by rfl)
example : SyntaxError true "super.x;" := rejects_sound (by rfl)
example : SyntaxError false "super();" := rejects_sound (by rfl)
example : SyntaxError true "super();" := rejects_sound (by rfl)
example : SyntaxError false "import x from 'lib';" := rejects_sound (by rfl)
example : SyntaxError true "import x from 'lib';" := rejects_sound (by rfl)
example : SyntaxError false "export function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "export function f(){}" := rejects_sound (by rfl)
example : check false "return /;/;" = none := by rfl
example : check false "`hi`;" = none := by rfl
example : check false "x\n++y;" = none := by rfl
example : check false "if(" = none := by rfl
example : check false "class X {" = none := by rfl
example : check false "var \\u00ff;" = none := by rfl
example : check false "while (x) {" = none := by rfl
example : check false "if(x) {" = none := by rfl
example : check false "/* return; */" = none := by rfl
example : check false "const x=3;" = none := by rfl
example : check false "x:{continue x;}" =
    some (.transfer [.named "x"] (.continues (some "x"))) := by rfl
example : ¬ SyntaxError false "function f(){return;}" := by
  refine control (claim := ⟨[.transfer [.function] .returns]⟩) (by rfl) ?_
  intro q mem
  cases mem with
  | head => exact .transfer (.here rfl)
  | tail _ absent => cases absent
#print axioms JsProof.Test262.Negative.ControlErrors.control
end JsProof.Test262.Negative.ControlErrors
